import Protagonist.FourthRelocate
import Protagonist.FourthReady
import Protagonist.SlotPriorPermit

namespace Joint.Fourth
open Lean Rule Machine Session CastStage EntrySources
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {s t u : Session} {q : Query} {p : Plan} {v : Joint.View} {vs : Target}
  {j : Json} {root x : State} {ls : List Label} {cap i : Nat} {o : Origin}

/-! 在原有第五层地址定义之前复核第四层旧许可。以计划载入的同一批结构和
    同一延迟名单为域。每个语义地址的完整 JSON 保持不变，编码下标允许不同。 -/
def InPlan (p : Plan) (cap : Nat) (j : Json) :=
  ∃ k, (assemble p.seed p.plans cap allowAll).get k = some j

theorem plan_fields (made : makePlan q = .ok p) :
    p.allowed = Support.restrictSlots q ∧ p.q = q := by
  unfold makePlan at made
  simp only [SlotBridge.bindOK] at made
  obtain ⟨_,_,h⟩ := made
  cases h
  exact ⟨rfl,rfl⟩

theorem plan_address (made : makePlan q = .ok p)
    (cols : q.target = v::vs) (seat : v.seat ∈ ModuleSupport.Delta.who)
    (init : Start q j root) (run : replay Round.program root ls = .ok x)
    (hit : exactView q.target x = true) :
    InPlan p cap j ↔ ∃ k, (p.family cap).get k = some j := by
  rw [Plan.family_eq,(plan_fields made).1]
  constructor
  · rintro ⟨i,got⟩
    refine Arrange.change_domain got ?_
    intro b roster plan _ k d dec eq
    exact SlotPrior.permitted made roster plan dec cols seat (eq.symm ▸ init) run hit
  · rintro ⟨i,got⟩
    exact Arrange.change_domain got (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)

theorem earlier_address {now : Query} (made : makePlan q = .ok p)
    (cols : now.target = v::vs) (seat : v.seat ∈ ModuleSupport.Delta.who)
    (init : Start now j root) (run : replay Round.program root ls = .ok x)
    (hit : exactView now.target x = true) (extended : now.extendsOld q = true) :
    InPlan p cap j ↔ ∃ k, (p.family cap).get k = some j := by
  rw [Plan.family_eq,(plan_fields made).1]
  constructor
  · rintro ⟨i,got⟩
    refine Arrange.change_domain got ?_
    intro b roster plan _ k d dec eq
    exact SlotPrior.permitted_earlier made roster plan dec cols seat (eq.symm ▸ init) run hit extended
  · rintro ⟨i,got⟩
    exact Arrange.change_domain got (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)

theorem real_plan (h : Issued s) (origin : InPlan s.plan cap j)
    (init : Start s.plan.q j root) (run : replay Round.program root ls = .ok x)
    (hit : exactView s.plan.q.target x = true) :
    ∃ k, (s.plan.family cap).get k = some j := by
  obtain ⟨v,vs,cols,seat⟩ := h.first
  rcases h.made with ⟨q,made⟩|empty
  · have eq := (plan_fields made).2
    subst q
    exact (plan_address made cols seat init run hit).mp origin
  · obtain ⟨_,got⟩ := origin
    unfold assemble Family.interleave at got
    obtain ⟨_,idx,_⟩ := weave_at got
    obtain ⟨_,_,pos⟩ := List.mem_flatMap.mp (List.mem_filter.mp (List.mem_of_getElem? idx)).1
    simp [empty] at pos

theorem shared_layer (o : Origin) (cap : Nat) :
    o.plan.family (atCap o cap) = o.plan.family cap := by
  unfold atCap
  cases w : o.shared with
  | none => rfl
  | some shared => exact (shared.property 0).symm.trans (shared.property cap)

end Joint.Fourth
