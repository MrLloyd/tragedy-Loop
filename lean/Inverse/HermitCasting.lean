import Rules.Casting

/-! 见 docs/inverse/opening-rules.md 第 5 节。F2 只检查仙人限度是否提供。
    直接检查正式制作库的全部表达，未对自然数或身份、事件作有限取样。 -/
namespace Inverse.HermitCasting
open Rule

private def safe : E → Bool
  | .lit _ | .var _ => true
  | .field w k => w == .now && k != "extra.limit" && k != "title"
  | .un op x => safe x || (op == .present && x == E.field .now "extra.limit")
  | .bin _ x y | .bind _ x y => safe x && safe y
  | .cond x y z | .fold _ _ x y z => safe x && safe y && safe z
  | .call _ x => safe x

private def allowed (lib : Library) : Bool := lib.all (fun d => safe d.body)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem checked : allowed Casting.library = true := by decide +kernel

private def ReadsAgree (s t : Snapshot) : Prop :=
  (∀ k, k ≠ "extra.limit" → k ≠ "title" → readAt s .now k = readAt t .now k) ∧
  (do let x ← readAt s .now "extra.limit"; Unary.present.apply x) =
  (do let y ← readAt t .now "extra.limit"; Unary.present.apply y)

private def Calls (s t : Snapshot) (lib : Library) : Prop :=
  ∀ k d ds, locate k lib = some (d,ds) → ∀ v,
    eval ds s [(d.arg,v)] d.body = eval ds t [(d.arg,v)] d.body

private theorem stable {s t : Snapshot} {lib : Library} (h : ReadsAgree s t)
    (calls : Calls s t lib) (e : E) (he : safe e = true) (env : Row) :
    eval lib s env e = eval lib t env e := by
  induction e generalizing env with
  | lit => simp only [eval.eq_1]
  | var => simp only [eval.eq_2]
  | field w k =>
    simp only [safe,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at he
    rw [eval.eq_3,eval.eq_3,he.1.1,h.1 _ he.1.2 he.2]
  | un op x ih =>
    simp only [safe,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at he
    rw [eval.eq_4,eval.eq_4]
    rcases he with hx | ⟨rfl,rfl⟩
    · rw [ih hx]
    · rw [eval.eq_3,eval.eq_3]
      exact h.2
  | bin op x y ix iy =>
    simp only [safe,Bool.and_eq_true] at he
    simp only [eval.eq_5,ix he.1,iy he.2]
  | cond x y z ix iy iz =>
    simp only [safe,Bool.and_eq_true] at he
    simp only [eval.eq_6,ix he.1.1,iy he.1.2,iz he.2]
  | bind k x y ix iy =>
    simp only [safe,Bool.and_eq_true] at he
    simp only [eval.eq_7,ix he.1,iy he.2]
  | fold i a x y z ix iy iz =>
    simp only [safe,Bool.and_eq_true] at he
    simp only [eval.eq_8,ix he.1.1,iy he.1.2,iz he.2]
  | call k x ix =>
    simp only [safe] at he
    rw [eval.eq_9,eval.eq_9,ix he]
    cases hv : eval lib t env x with
    | error => rfl
    | ok v =>
      simp only [Bind.bind,Except.bind]
      split
      · exact calls _ _ _ (by assumption) v
      · rfl

private theorem resolved {s t : Snapshot} (h : ReadsAgree s t) (lib : Library)
    (ok : allowed lib = true) : Calls s t lib := by
  induction lib with
  | nil => intro k d ds eq; contradiction
  | cons hd tl ih =>
    simp only [allowed,List.all_cons,Bool.and_eq_true] at ok
    have rest := ih ok.2
    intro k d ds eq v
    rw [locate] at eq
    split at eq
    · cases eq
      exact stable h rest _ ok.1 _
    · exact rest k d ds eq v

private theorem same_query {s t : Snapshot} {lib : Library}
    (h : ReadsAgree (restrict Casting.schema 0 s) (restrict Casting.schema 0 t))
    (ok : allowed lib = true) (k : String) (arg : V) :
    query Casting.schema 0 lib s k arg = query Casting.schema 0 lib t k arg := by
  unfold query
  cases hl : locate k lib with
  | none => rfl
  | some pair =>
    obtain ⟨d,ds⟩ := pair
    have he := resolved h lib ok k d ds hl arg
    cases hc : check Casting.schema 0 lib with
    | error => rfl
    | ok => simp only [need,Bind.bind,Except.bind,he]

/-- 可见性筛选只依赖字段名，对重复字段也保留首次命中语义。 -/
private theorem visible_lookup (σ : Schema) (r : Row) (k : String) :
    (visibleRow σ 0 .now r).lookup k =
      if (grant σ 0 .now k).isSome then r.lookup k else none := by
  induction r with
  | nil => simp [visibleRow]
  | cons hd tail ih =>
    obtain ⟨j,v⟩ := hd
    unfold visibleRow at *
    by_cases h : k = j
    · subst j
      cases hg : (grant σ 0 .now k).isSome <;> simp [hg,List.lookup_cons,ih]
    · cases hg : (grant σ 0 .now j).isSome <;>
        simp [hg,List.lookup_cons,beq_eq_false_iff_ne.mpr h,ih]

private theorem agrees {r t : Row} {x y : Nat}
    (same : ∀ k, k ≠ "extra.limit" → r.lookup k = t.lookup k)
    (hx : r.lookup "extra.limit" = some (.just (.n x)))
    (hy : t.lookup "extra.limit" = some (.just (.n y))) :
    ReadsAgree (restrict Casting.schema 0 ⟨r,[],[],[]⟩)
      (restrict Casting.schema 0 ⟨t,[],[],[]⟩) := by
  constructor
  · intro k hk _
    simp only [readAt,restrict,visible_lookup,same _ hk]
  · simp only [readAt,restrict,visible_lookup,hx,hy]
    split <;> rfl

/-- 允许不同自然数，包括零。两行都必须满足原制作类型要求且字段已提供。 -/
theorem diagnose_eq {r t : Row} {x y : Nat}
    (hr : Casting.compatibleRow r = true) (ht : Casting.compatibleRow t = true)
    (same : ∀ k, k ≠ "extra.limit" → r.lookup k = t.lookup k)
    (hx : r.lookup "extra.limit" = some (.just (.n x)))
    (hy : t.lookup "extra.limit" = some (.just (.n y))) (unresolved : Option String) :
    Casting.diagnose r unresolved = Casting.diagnose t unresolved := by
  rw [Casting.diagnose,Casting.diagnose,if_pos hr,if_pos ht]
  exact same_query (agrees same hx hy) checked _ _

theorem validate_eq {r t : Row} {x y : Nat}
    (hr : Casting.compatibleRow r = true) (ht : Casting.compatibleRow t = true)
    (same : ∀ k, k ≠ "extra.limit" → r.lookup k = t.lookup k)
    (hx : r.lookup "extra.limit" = some (.just (.n x)))
    (hy : t.lookup "extra.limit" = some (.just (.n y))) :
    Casting.validate r = Casting.validate t := by
  unfold Casting.validate
  rw [diagnose_eq hr ht same hx hy]

theorem valid_iff {r t : Row} {x y : Nat}
    (hr : Casting.compatibleRow r = true) (ht : Casting.compatibleRow t = true)
    (same : ∀ k, k ≠ "extra.limit" → r.lookup k = t.lookup k)
    (hx : r.lookup "extra.limit" = some (.just (.n x)))
    (hy : t.lookup "extra.limit" = some (.just (.n y))) :
    Casting.Valid r ↔ Casting.Valid t := by
  rw [← Casting.validate_iff,← Casting.validate_iff,validate_eq hr ht same hx hy]

def changeValue (y : Nat) (k : String) (v : V) : V :=
  if k = "extra.limit" then
    match v with
    | .just (.n _) => .just (.n y)
    | _ => v
  else v

/-- 仅替换原本提供的自然数限度，缺席时不补字段。 -/
def retune (y : Nat) (r : Row) : Row :=
  r.map fun (k,v) => (k,changeValue y k v)

private theorem value_shape (y : Nat) (k : String) (v : V) :
    (changeValue y k v).ty = v.ty ∧ (changeValue y k v).valid = v.valid := by
  unfold changeValue
  split
  · split <;> exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

theorem retune_compatible (y : Nat) (r : Row) :
    Casting.compatibleRow (retune y r) = Casting.compatibleRow r := by
  have ty : (retune y r).map (fun (k,x) => (k,x.ty)) = r.map (fun (k,x) => (k,x.ty)) := by
    rw [retune,List.map_map,List.map_inj_left]
    rintro ⟨k,v⟩ _
    exact congrArg (Prod.mk k) (value_shape y k v).1
  have good : (retune y r).all (fun (_,x) => x.valid) = r.all (fun (_,x) => x.valid) := by
    rw [retune,List.all_map]
    apply congrArg (List.all r)
    funext kv
    exact (value_shape y kv.1 kv.2).2
  rw [Casting.compatibleRow,Casting.compatibleRow,ty,good]

private theorem retune_lookup (y : Nat) (r : Row) (k : String) :
    (retune y r).lookup k = (r.lookup k).map (changeValue y k) := by
  induction r with
  | nil => rfl
  | cons hd tail ih =>
    obtain ⟨j,v⟩ := hd
    unfold retune at *
    by_cases h : k = j
    · subst j
      simp [List.lookup_cons]
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr h,ih]

theorem retune_other (y : Nat) (r : Row) (k : String) (hk : k ≠ "extra.limit") :
    (retune y r).lookup k = r.lookup k := by
  rw [retune_lookup]
  cases r.lookup k <;> simp [changeValue,hk]

theorem retune_limit {r : Row} {x : Nat}
    (hx : r.lookup "extra.limit" = some (.just (.n x))) (y : Nat) :
    (retune y r).lookup "extra.limit" = some (.just (.n y)) := by
  rw [retune_lookup,hx]
  rfl

private theorem retune_agrees (y : Nat) (r : Row) :
    ReadsAgree (restrict Casting.schema 0 ⟨retune y r,[],[],[]⟩)
      (restrict Casting.schema 0 ⟨r,[],[],[]⟩) := by
  constructor
  · intro k hk _
    simp only [readAt,restrict,visible_lookup,retune_other y r k hk]
  · simp only [readAt,restrict,visible_lookup,retune_lookup]
    split
    · cases r.lookup "extra.limit" with
      | none => rfl
      | some v =>
        cases v with
        | just v => cases v <;> rfl
        | _ => rfl
    · rfl

/-- 代入任意自然数保持全部制作诊断，无须额外假设修改后的行兼容。 -/
theorem retune_validate_eq (r : Row) (y : Nat) :
    Casting.validate (retune y r) = Casting.validate r := by
  unfold Casting.validate Casting.diagnose
  rw [retune_compatible,same_query (retune_agrees y r) checked]

theorem retune_valid_iff (r : Row) (y : Nat) :
    Casting.Valid (retune y r) ↔ Casting.Valid r := by
  rw [← Casting.validate_iff,← Casting.validate_iff,retune_validate_eq]

/-- 只改写类型正确的标题，便于对任意制作行保持类型检查的原值。 -/
def blankTitle (r : Row) : Row :=
  r.map fun (k,v) => (k,if k = "title" then
    match v with
    | .key sort _ => V.key sort ""
    | _ => v
    else v)

theorem blank_other (r : Row) (k : String) (hk : k ≠ "title") :
    (blankTitle r).lookup k = r.lookup k := by
  induction r with
  | nil => rfl
  | cons hd tail ih =>
    obtain ⟨j,v⟩ := hd
    unfold blankTitle at *
    by_cases h : k = j
    · subst j; simp [List.lookup_cons,hk]
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr h,ih]

private theorem blank_compatible (r : Row) :
    Casting.compatibleRow (blankTitle r) = Casting.compatibleRow r := by
  have ty : (blankTitle r).map (fun (k,x) => (k,x.ty)) = r.map (fun (k,x) => (k,x.ty)) := by
    rw [blankTitle,List.map_map,List.map_inj_left]
    rintro ⟨k,v⟩ _
    by_cases h : k = "title" <;> simp only [Function.comp_apply,h,if_true,if_false] <;>
      cases v <;> rfl
  have good : (blankTitle r).all (fun (_,x) => x.valid) = r.all (fun (_,x) => x.valid) := by
    rw [blankTitle,List.all_map]
    apply congrArg (List.all r)
    funext kv
    rcases kv with ⟨k,v⟩
    by_cases h : k = "title" <;> simp only [Function.comp_apply,h,if_true,if_false] <;>
      cases v <;> rfl
  rw [Casting.compatibleRow,Casting.compatibleRow,ty,good]

theorem blank_valid_iff (r : Row) : Casting.Valid (blankTitle r) ↔ Casting.Valid r := by
  have agree : ReadsAgree (restrict Casting.schema 0 ⟨blankTitle r,[],[],[]⟩)
      (restrict Casting.schema 0 ⟨r,[],[],[]⟩) := by
    constructor
    · intro k _ hk
      simp only [readAt,restrict,visible_lookup,blank_other r k hk]
    · simp only [readAt,restrict,visible_lookup,blank_other r "extra.limit" (by decide)]
  rw [Casting.Valid,Casting.Valid,blank_compatible,same_query agree checked]

end Inverse.HermitCasting
