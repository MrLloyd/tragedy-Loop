import Inverse.PlanCoverage
import Rules.EventRosterName
import Space.SafetyFrame

/-! 由正式制作成功反推方案字段。见 docs/math/foundation/config.md 的 F2
    和 docs/inverse/construction.md 的有限结构生成。 -/
namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

theorem params_pass {r} (valid : Valid r) :
    eval (after checks "F2.附参") (validView r) [("_单位",.b true)] paramsOK = .ok (.b true) :=
  checked_test (k := "F2.附参") (f := "附参") valid
    (List.mem_iff_getElem?.mpr ⟨8,rfl⟩) ⟨_,_,rfl,rfl,rfl⟩

theorem allocation_pass {r} (valid : Valid r) :
    eval (after checks "F2.获配") (validView r) [("_单位",.b true)] allocationOK = .ok (.b true) :=
  checked_test (k := "F2.获配") (f := "槽分配") valid
    (List.mem_iff_getElem?.mpr ⟨10,rfl⟩) ⟨_,_,rfl,rfl,rfl⟩

theorem legal_covers {r} (valid : Valid r) : Covers Casting.schema r := by
  have ok := valid.1
  simp only [compatibleRow,Bool.and_eq_true,beq_iff_eq] at ok
  exact Invariant.covered_of_shape ok.1 ok.2

theorem legal_reads {r} (valid : Valid r) : Readable Casting.schema 0 (validView r) := by
  intro w k t granted
  obtain ⟨f,found,ty⟩ := permission granted
  have mem := List.mem_of_find?_eq_some found
  obtain ⟨⟨name,type⟩,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨x,look,ok⟩ := legal_covers valid _ _ found
  cases w with
  | now =>
    simp only [readAt,validView,restrict,visible_lookup granted,look,ty]
    exact ⟨_,rfl,ok⟩
  | past | frozen => unfold grant at granted; rw [found] at granted; contradiction

theorem legal_closed {r} (valid : Valid r) : Closed Casting.schema 0 Casting.library := by
  have h := valid.2
  unfold query at h
  obtain ⟨u,eq,_⟩ := ok_bind h
  exact check_sound eq

theorem legal_field {r k t} (valid : Valid r) (ok : grant Casting.schema 0 .now k = some t) :
    ∃ v, (validView r).now.lookup k = some v ∧ Typed v t := by
  obtain ⟨v,h,ht⟩ := legal_reads valid _ _ _ ok
  exact ⟨v,need_hit h,ht⟩

def optV (t : Ty) (f : α → V) (a : Option α) : V :=
  (a.map fun k => V.just (f k)).getD (.null t)

structure Fields (r : Row) (m y : String) (x : List String) (b : Option Nat)
    (added y2 : Option String) : Prop where
  modKey : (validView r).now.lookup "m" = some (.key "模组" m)
  mainKey : (validView r).now.lookup "y" = some (.key "规则" y)
  order : (validView r).now.lookup "x" = some (.many .seq ruleT (x.map (V.key "规则")))
  amount : (validView r).now.lookup "extra.b" = some (optV .nat V.n b)
  addition : (validView r).now.lookup "extra.added" = some (optV roleT (V.key "身份") added)
  alternate : (validView r).now.lookup "extra.y2" = some (optV ruleT (V.key "规则") y2)

theorem as_keys {vs k} (good : Elements vs (.key k)) :
    ∃ xs : List String, vs = xs.map (V.key k) := by
  induction vs with
  | nil => exact ⟨[],rfl⟩
  | cons v vs ih =>
    obtain ⟨s,rfl⟩ := typed_key (good _ List.mem_cons_self)
    obtain ⟨ss,rfl⟩ := ih (fun _ h => good _ (List.mem_cons_of_mem _ h))
    exact ⟨s :: ss,rfl⟩

private theorem as_opt {v t} {f : α → V}
    (project : ∀ u, Typed u t → ∃ x, u = f x) (ok : Typed v (.opt t)) :
    ∃ x, v = optV t f x := by
  rcases typed_opt ok with rfl | ⟨u,rfl,g⟩
  · exact ⟨none,rfl⟩
  · obtain ⟨x,rfl⟩ := project u g
    exact ⟨some x,rfl⟩

theorem fields {r} (valid : Valid r) : ∃ m y x b added y2, Fields r m y x b added y2 := by
  have read := fun k t => legal_field (k := k) (t := t) valid
  obtain ⟨_,hm,tm⟩ := read "m" scopeT rfl
  obtain ⟨m,rfl⟩ := typed_key tm
  obtain ⟨_,hy,ty⟩ := read "y" ruleT rfl
  obtain ⟨y,rfl⟩ := typed_key ty
  obtain ⟨_,hx,tx⟩ := read "x" (seqT ruleT) rfl
  obtain ⟨_,rfl,ts⟩ := typed_many tx
  obtain ⟨x,rfl⟩ := as_keys ts
  obtain ⟨_,hb,tb⟩ := read "extra.b" (.opt .nat) rfl
  obtain ⟨b,rfl⟩ := as_opt (f := V.n) (fun _ => typed_nat) tb
  obtain ⟨_,ha,ta⟩ := read "extra.added" (.opt roleT) rfl
  obtain ⟨a,rfl⟩ := as_opt (f := V.key "身份") (fun _ => typed_key) ta
  obtain ⟨_,hz,tz⟩ := read "extra.y2" (.opt ruleT) rfl
  obtain ⟨z,rfl⟩ := as_opt (f := V.key "规则") (fun _ => typed_key) tz
  exact ⟨m,y,x,b,a,z,hm,hy,hx,hb,ha,hz⟩

end Inverse.RecoverPlan
