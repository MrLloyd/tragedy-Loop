import Rules.EffectiveExact

/-! 将完整历史的定义代入两处实际入口，其余标签与原始边等价。 -/
namespace Audit.Algebra
open Rule Rule.Machine Rule.Round Rule.Friendly.Evidence Rule.Space.Cost
example (c s) (h : ∃ first, Flow.beginGame program extra c = .ok first ∧ Reach program first s)
    (n) (norm : normalize program s = .ok (some n)) (l t) :
    reviewStep program s policy l = .ok t ↔
    step program s l = .ok t ∧
    (if n.node.point = 200 then ∃ v, (v = stopV "结束" ∨ v ∈ (sample s).tree ∨
      ∃ x ∈ (sample s).rows, x.1 = v ∧ ¬ Retry.excluded ((sample s).readings x).c
        ((sample s).readings x).h (Retry.ask ((sample s).owner.pair x.2))) ∧
        l = ⟨n.mode,[v]⟩
     else if n.node.point = 219 then ∃ a, Wizard (here s n) a ∧
       (l = ⟨n.mode,[stopV "放弃"]⟩ ∨
        (l = ⟨n.mode,[stopV "加槽"]⟩ ∧ (a.wm → a.now.ex < 30)))
     else True) := reviewed_iff h norm _ _

#print Rule.Retry.excluded
#print Rule.Retry.refused
#print axioms Rule.Friendly.Evidence.Log.witness_history
#print axioms Rule.Friendly.Evidence.unmarked
#print axioms Rule.Friendly.Evidence.full_scan
#print axioms Rule.Friendly.Evidence.reviewed_iff
end Audit.Algebra
