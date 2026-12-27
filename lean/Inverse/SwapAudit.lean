import Rules.Casting

/-! 副线交换的读集证明。见 docs/inverse/shared-checks.md。
    仅当字段除副线外相同，且副线仅以成员方式读取时复用表达值。
    F2.选择 单独核验实际求值结果，诊断值与失败也参与比较。 -/
namespace Inverse.Swap
open Rule

private def gate := "F2.选择"
private def safe : E → Bool
  | .lit _ | .var _ => true
  | .field w k => w == .now && k != "x"
  | .un _ x => safe x
  | .bin op x y => safe y && (safe x ||
      (op == .member && (x == Casting.f "x" || x == Casting.selected)))
  | .cond x y z | .fold _ _ x y z => safe x && safe y && safe z
  | .bind _ x y => safe x && safe y
  | .call k x => safe x && (k != gate || x == E.b true)

private def rest (s : Snapshot) := s.now.filter fun kv => kv.1 != "x"

private def reversed (s t : Snapshot) : Bool :=
  rest s == rest t && match s.now.lookup "x" with
  | some (.many .seq ty [a,b]) => t.now.lookup "x" == some (.many .seq ty [b,a])
  | _ => false

private theorem fixed (xs : Row) (k : String) (hk : k ≠ "x") :
    (xs.filter (fun kv => kv.1 != "x")).lookup k = xs.lookup k := by
  induction xs with
  | nil => rfl
  | cons hd tail ih =>
    obtain ⟨s,v⟩ := hd
    by_cases e : s = "x"
    · subst s
      simp [List.lookup,beq_eq_false_iff_ne.mpr hk,ih]
    · simp [List.lookup,e,ih]

private theorem sameRead {s t : Snapshot} (h : reversed s t = true)
    (k : String) (hk : k ≠ "x") : readAt s .now k = readAt t .now k := by
  have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  have lk := congrArg (List.lookup k) eq
  simp only [rest, fixed _ _ hk] at lk
  simp only [readAt,lk]

private theorem readX {s t : Snapshot} (h : reversed s t = true) :
    ∃ ty a b, readAt s .now "x" = .ok (.many .seq ty [a,b]) ∧
      readAt t .now "x" = .ok (.many .seq ty [b,a]) := by
  unfold reversed at h
  replace h := (Bool.and_eq_true_iff.mp h).2
  split at h
  · rename_i ty a b e
    exact ⟨ty,a,b,by simp [readAt,need,e],by simp [readAt,need,beq_iff_eq.mp h]⟩
  · contradiction

private theorem member_eq (ty : Ty) (a b : V) (xs : List V) (r : Result V) :
    (do let item ← r; Binary.member.apply (.many .seq ty (xs ++ [a,b])) item) =
    (do let item ← r; Binary.member.apply (.many .seq ty (xs ++ [b,a])) item) := by
  cases r with
  | error => rfl
  | ok item =>
    have h : (xs ++ [a,b]).contains item = (xs ++ [b,a]).contains item := by
      rw [Bool.eq_iff_iff]
      simp [List.contains_iff_mem,or_comm,or_left_comm,or_assoc]
    simp only [Bind.bind,Except.bind,Binary.apply,h]

private theorem swapped {s t : Snapshot} (h : reversed s t = true)
    (lib : Library) (env : Row) (x : E) (hx : x = Casting.f "x" ∨ x = Casting.selected)
    (r : Result V) :
    (do let values ← eval lib s env x; let item ← r; Binary.member.apply values item) =
    (do let values ← eval lib t env x; let item ← r; Binary.member.apply values item) := by
  obtain ⟨ty,a,b,hs,ht⟩ := readX h
  rcases hx with rfl | rfl
  · simp only [Casting.f,eval.eq_3,hs,ht,Bind.bind,Except.bind]
    exact member_eq ty a b [] r
  · have hy := sameRead h "y" (by decide)
    cases hv : readAt t .now "y" with
    | error =>
      simp only [Casting.selected,Casting.f,E.cat,E.one,eval.eq_5,eval.eq_4,eval.eq_3,
        hs,ht,hy,hv,Bind.bind,Except.bind]
    | ok y =>
      simp only [Casting.selected,Casting.f,E.cat,E.one,eval.eq_5,eval.eq_4,eval.eq_3,
        hs,ht,hy,hv,Bind.bind,Except.bind,Unary.apply,Binary.apply,V.pack,arrange]
      exact member_eq y.ty a b [y] r

private def Calls (s t : Snapshot) (lib : Library) : Prop :=
  ∀ k d ds, locate k lib = some (d,ds) → ∀ v, k ≠ gate ∨ v = .b true →
    eval ds s [(d.arg,v)] d.body = eval ds t [(d.arg,v)] d.body

private theorem stable {s t : Snapshot} {lib : Library} (h : reversed s t = true)
    (calls : Calls s t lib) (e : E) (he : safe e = true) (env : Row) :
    eval lib s env e = eval lib t env e := by
  induction e generalizing env with
  | lit => simp only [eval.eq_1]
  | var => simp only [eval.eq_2]
  | field w k =>
    simp only [safe,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at he
    rw [eval.eq_3,eval.eq_3,he.1,sameRead h k he.2]
  | un op x ih =>
    simp only [safe] at he
    simp only [eval.eq_4,ih he]
  | bin op x y ihx ihy =>
    simp only [safe,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at he
    rw [eval.eq_5,eval.eq_5,ihy he.1]
    rcases he.2 with hx | ⟨rfl,hx⟩
    · rw [ihx hx]
    · exact swapped h lib env x hx _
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
    simp only [safe,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at he
    rw [eval.eq_9,eval.eq_9,ix he.1]
    cases hv : eval lib t env x with
    | error => rfl
    | ok v =>
      have ok : k ≠ gate ∨ v = V.b true := by
        rcases he.2 with hn | rfl
        · exact Or.inl hn
        · simp [E.b,eval.eq_1,Pure.pure,Except.pure] at hv
          exact Or.inr hv.symm
      simp only [Bind.bind,Except.bind]
      split
      · exact calls _ _ _ (by assumption) v ok
      · rfl

private def allowed (lib : Library) : Bool :=
  lib.all fun d => d.key == gate || safe d.body

private def sameOK : Result V → Result V → Bool
  | .ok x, .ok y => x == y
  | _, _ => false

private theorem sameOK_eq {x y} (h : sameOK x y = true) : x = y := by
  cases x <;> cases y <;> simp_all [sameOK]

private def gates (s t : Snapshot) : Library → Bool
  | [] => true
  | d :: ds =>
    (d.key != gate ||
      sameOK (eval ds s [(d.arg,.b true)] d.body) (eval ds t [(d.arg,.b true)] d.body)) &&
    gates s t ds

private theorem resolved {s t : Snapshot} (h : reversed s t = true) (lib : Library)
    (audit : allowed lib = true) (checked : gates s t lib = true) : Calls s t lib := by
  induction lib with
  | nil => intro k d ds eq; contradiction
  | cons head tail ih =>
    simp only [allowed,List.all_cons,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at audit
    simp only [gates,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at checked
    have rest := ih audit.2 checked.2
    intro k d ds eq v use
    rw [locate] at eq
    split at eq
    · rename_i linked
      have link := beq_iff_eq.mp linked
      cases eq
      by_cases isGate : head.key = gate
      · have vk := use.resolve_left (fun hn => hn (link.symm.trans isGate))
        subst v
        exact sameOK_eq (checked.1.resolve_left (fun hn => hn isGate))
      · exact stable h rest _ (audit.1.resolve_left isGate) _
    · exact rest k d ds eq v use

private theorem sameQuery (r u : Row) (lib : Library) (v : V)
    (calls : Calls (restrict Casting.schema 0 ⟨r,[],[],[]⟩)
      (restrict Casting.schema 0 ⟨u,[],[],[]⟩) lib) :
    query Casting.schema 0 lib ⟨r,[],[],[]⟩ "F2.Valid" v =
    query Casting.schema 0 lib ⟨u,[],[],[]⟩ "F2.Valid" v := by
  unfold query
  cases hl : locate "F2.Valid" lib with
  | none => rfl
  | some pair =>
    obtain ⟨d,ds⟩ := pair
    have he := calls _ d ds hl v (Or.inl (by decide))
    cases hc : check Casting.schema 0 lib with
    | error => rfl
    | ok =>
      simp only [need,Bind.bind,Except.bind,he]

/-- 仅检查原规则表达的数据依赖。若将来新增顺序读取，复用路径自动关闭。 -/
def audited : Bool := allowed Casting.library

def reusable (r u : Row) : Bool :=
  let s := restrict Casting.schema 0 ⟨r,[],[],[]⟩
  let t := restrict Casting.schema 0 ⟨u,[],[],[]⟩
  audited && (Casting.compatibleRow r == Casting.compatibleRow u) &&
    reversed s t && gates s t Casting.library

theorem validate_eq {r u} (h : reusable r u = true) :
    Casting.validate r = Casting.validate u := by
  simp only [reusable,Bool.and_eq_true,beq_iff_eq] at h
  have calls := resolved h.1.2 Casting.library h.1.1.1 h.2
  unfold Casting.validate Casting.diagnose
  rw [h.1.1.2,sameQuery r u _ _ calls]

/-! 构造阶段只读取两个槽表达。它们的依赖全在制作校验器以后的子库中。 -/
private def slotLib := Casting.assignment ++ Casting.catalog

private theorem shorten (s : Snapshot) (e : E) (he : e = Casting.supplied ∨ e = Casting.slots) :
    eval Casting.library s [] e = eval slotLib s [] e := by
  rcases he with rfl | rfl
  · unfold Casting.supplied Casting.expr
    simp only [eval.eq_9,E.b,eval.eq_1]
    rfl
  · unfold Casting.slots
    simp only [eval.eq_9,E.b,eval.eq_1]
    rfl

def slotAudit : Bool := allowed slotLib

def canShare (r u : Row) (e : E) : Bool :=
  let s := restrict Casting.schema 0 ⟨r,[],[],[]⟩
  let t := restrict Casting.schema 0 ⟨u,[],[],[]⟩
  (e == Casting.supplied || e == Casting.slots) && safe e && slotAudit &&
    reversed s t && gates s t slotLib

theorem slot_eval_eq {r u e} (h : canShare r u e = true) :
    eval Casting.library (restrict Casting.schema 0 ⟨r,[],[],[]⟩) [] e =
    eval Casting.library (restrict Casting.schema 0 ⟨u,[],[],[]⟩) [] e := by
  simp only [canShare,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  have calls := resolved h.1.2 slotLib h.1.1.2 h.2
  rw [shorten _ _ h.1.1.1.1,shorten _ _ h.1.1.1.1]
  exact stable h.1.2 calls e h.1.1.1.2 []

end Inverse.Swap
