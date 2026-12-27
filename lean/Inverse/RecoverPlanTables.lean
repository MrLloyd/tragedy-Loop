import Inverse.RecoverPlanFields
namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence
open PlanCoverage CastingPlan

set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

/-- 目录、自带身份、槽表读取只需要这三组字段。其余 C 列在投影时可直接省去。 -/
private def listing := ["F1.规则","F1.身份"]
private def supply := ["F2.自带身份","F2.贡献","F2.所选","F1.规则"]
private def slotKeys := ["F2.槽","F1.身份","F2.贡献","F2.所选","F1.规则"]
private def basisKeys := ["m","y","x","extra.b"]

private theorem roots :
    sealedReads Casting.library ["m"] listing = true ∧
    sealedReads Casting.library basisKeys supply = true ∧
    sealedReads Casting.library ("extra.added" :: basisKeys) slotKeys = true := by
  decide +kernel

variable {r : Row} {m y : String} {x : List String} {b : Option Nat} {a z : Option String}

private theorem agree (h : Fields r m y x b a z) :
    EqualOn (validView r) (validView (scope m)) ["m"] ∧
    EqualOn (validView r) (validView (makeBasis (scope m) y x b)) basisKeys ∧
    EqualOn (validView r) (validView (addField (makeBasis (scope m) y x b) a))
      ("extra.added" :: basisKeys) := by
  refine ⟨?_,?_,?_⟩ <;> intro k hk <;>
    simp only [basisKeys,List.mem_cons,List.not_mem_nil,or_false] at hk
  · subst k; exact h.modKey
  · rcases hk with rfl|rfl|rfl|rfl
    · exact h.modKey
    · exact h.mainKey
    · exact h.order
    · exact h.amount
  · rcases hk with rfl|rfl|rfl|rfl|rfl
    · exact h.addition
    · exact h.modKey
    · exact h.mainKey
    · exact h.order
    · exact h.amount

theorem tables_eq (h : Fields r m y x b a z) :
    eval Casting.library (validView r) [] rules =
      eval Casting.library (validView (scope m)) [] rules ∧
    eval Casting.library (validView r) [] identities =
      eval Casting.library (validView (scope m)) [] identities ∧
    eval Casting.library (validView r) [] supplied =
      eval Casting.library (validView (makeBasis (scope m) y x b)) [] supplied ∧
    eval Casting.library (validView r) [] slots =
      eval Casting.library (validView (addField (makeBasis (scope m) y x b) a)) [] slots := by
  obtain ⟨u,v,w⟩ := agree h
  exact ⟨frame_eval u _ roots.1 _ _ (by decide),frame_eval u _ roots.1 _ _ (by decide),
    frame_eval v _ roots.2.1 _ _ (by decide),frame_eval w _ roots.2.2 _ _ (by decide)⟩

theorem decode_all {α β : Type} {f : α → Result β} {xs : List α}
    (all : ∀ x ∈ xs, ∃ y, f x = .ok y) : ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := all _ List.mem_cons_self
    obtain ⟨ys,hys⟩ := ih (fun _ h => all _ (List.mem_cons_of_mem _ h))
    exact ⟨y::ys,by rw [List.mapM_cons,hy,hys];rfl⟩

theorem decode_mem {α β : Type} {f : α → Result β} {xs : List α} {ys x}
    (ok : xs.mapM f = .ok ys) (mem : x ∈ xs) : ∃ y ∈ ys, f x = .ok y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a as ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨u,hu,rest⟩ := ok_bind ok
    obtain ⟨us,hus,eq⟩ := ok_bind rest
    cases eq
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,List.mem_cons_self,hu⟩
    · obtain ⟨v,hv,r⟩ := ih hus m
      exact ⟨v,List.mem_cons_of_mem _ hv,r⟩

private theorem decodes_rule {v} (good : Typed v Constants.ruleRowT) :
    ∃ u, ruleRow v = .ok u := by
  obtain ⟨_,_,rfl,_,more⟩ := typed_pair good
  obtain ⟨_,_,rfl,tag,more⟩ := typed_pair more
  obtain ⟨_,_,rfl,kind,_⟩ := typed_pair more
  obtain ⟨_,rfl⟩ := typed_key tag
  obtain ⟨_,rfl⟩ := typed_bit kind
  exact ⟨_,rfl⟩

private theorem decodes_role {v} (good : Typed v Constants.identityT) :
    ∃ u, roleRow v = .ok u := by
  obtain ⟨_,_,rfl,_,more⟩ := typed_pair good
  obtain ⟨_,_,rfl,_,more⟩ := typed_pair more
  obtain ⟨_,_,rfl,role,_⟩ := typed_pair more
  obtain ⟨_,rfl⟩ := typed_key role
  exact ⟨_,rfl⟩

private def sourceRow (v : V) : Result (String × Nat) := do
  let .pair (.key _ k) (.n n) := v | throw "槽来源格式错误"
  return (k,n)

theorem decodes_slot {v} (good : Typed v slotT) : ∃ u, readSlot v = .ok u := by
  obtain ⟨_,_,rfl,face,sources⟩ := typed_pair good
  obtain ⟨_,_,rfl,front,back⟩ := typed_pair face
  obtain ⟨name,rfl⟩ := typed_key front
  obtain ⟨ss,rfl,elem⟩ := typed_many sources
  have map : ∃ ys, ss.mapM sourceRow = .ok ys := by
    apply decode_all
    intro x hx
    obtain ⟨_,_,rfl,k,n⟩ := typed_pair (elem x hx)
    obtain ⟨_,rfl⟩ := typed_key k
    obtain ⟨_,rfl⟩ := typed_nat n
    exact ⟨_,rfl⟩
  obtain ⟨ys,hy⟩ := map
  rcases typed_opt back with rfl|⟨_,rfl,key⟩
  · change ∃ u, (ss.mapM sourceRow).bind (fun src => .ok (Slot.mk name none src)) = .ok u
    rw [hy]
    exact ⟨_,rfl⟩
  · obtain ⟨other,rfl⟩ := typed_key key
    change ∃ u, (ss.mapM sourceRow).bind (fun src => .ok (Slot.mk name (some other) src)) = .ok u
    rw [hy]
    exact ⟨_,rfl⟩

/-- 对实际制作行求值的原始列，以及严格按槽两面和来源袋解码的结果。 -/
def Decoded {α} (r : Row) (e : E) (t : Ty) (decode : V → Result α) (out : List α) : Prop :=
  ∃ vs, eval Casting.library (validView r) [] e = .ok (.many .seq t vs) ∧
    Elements vs t ∧ vs.mapM decode = .ok out

private theorem decoded {α : Type} {e t} {decode : V → Result α} (valid : Valid r)
    (inf : infer Casting.schema 0 Casting.library [] "" e = .ok (seqT t))
    (ok : ∀ {v}, Typed v t → ∃ u, decode v = .ok u) : ∃ out, Decoded r e t decode out := by
  obtain ⟨_,ev,ty⟩ := eval_total (legal_reads valid) (legal_closed valid) (vacuous []) inf
  obtain ⟨vs,rfl,good⟩ := typed_many ty
  obtain ⟨out,map⟩ := decode_all (f := decode) (fun v mem => ok (good v mem))
  exact ⟨out,vs,ev,good,map⟩

theorem table_of_decoded {α} {e t} {decode : V → Result α} {out : List α} {u : Row}
    (h : Decoded r e t decode out)
    (eq : eval Casting.library (validView r) [] e = eval Casting.library (validView u) [] e) :
    table u e decode = .ok out := by
  obtain ⟨vs,ev,_,map⟩ := h
  have same : CastingPlan.rows u e = .ok vs := by
    unfold CastingPlan.rows
    change (eval Casting.library (validView u) [] e).bind _ = _
    rw [← eq,ev]
    rfl
  unfold table
  rw [same]
  exact map

structure Tables (r : Row) (rs : List (String × Bool)) (ids given : List String)
    (ss : List Slot) : Prop where
  ruleTable : Decoded r rules Constants.ruleRowT ruleRow rs
  identityTable : Decoded r identities Constants.identityT roleRow ids
  suppliedTable : Decoded r supplied roleT suppliedRow given
  slotTable : Decoded r slots slotT readSlot ss

theorem tables (valid : Valid r) : ∃ rs ids given ss, Tables r rs ids given ss := by
  obtain ⟨rs,hr⟩ := decoded (e := rules) valid rfl decodes_rule
  obtain ⟨ids,hi⟩ := decoded (e := identities) valid rfl decodes_role
  obtain ⟨given,hg⟩ := decoded (e := supplied) (t := roleT) (decode := suppliedRow) valid rfl
    (by intro v g; obtain ⟨_,rfl⟩ := typed_key g; exact ⟨_,rfl⟩)
  obtain ⟨ss,hs⟩ := decoded (e := slots) valid rfl decodes_slot
  exact ⟨rs,ids,given,ss,hr,hi,hg,hs⟩

theorem supplied_raw {given : List String} (h : Decoded r supplied roleT suppliedRow given) :
    eval Casting.library (validView r) [] supplied =
      .ok (.many .seq roleT (given.map (V.key "身份"))) := by
  obtain ⟨vs,ev,typed,decoded⟩ := h
  obtain ⟨xs,rfl⟩ := as_keys typed
  have eq : (xs.map (V.key "身份")).mapM suppliedRow = .ok xs := by
    clear ev typed decoded
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.mapM_cons,ih]
      rfl
  rw [eq] at decoded
  cases decoded
  exact ev


end Inverse.RecoverPlan
