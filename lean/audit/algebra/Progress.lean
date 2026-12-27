import Rules.Reachability

/-! 与旧验收相同的初态及成功单步量化，独立书写，包含所有输入、抽取和任意有限历史。 -/
namespace Audit.Algebra
open Rule Rule.Machine Rule.Round Rule.Space.Cost

def raw (c : Lean.Json) (s : State) : Prop :=
  ∃ first, Flow.beginGame program extra c = .ok first ∧ Reach program first s

example : ∀ c s, raw c s → outcome s = none → ∃ l t, step program s l = .ok t :=
  Rule.reachable_progress
example : ∀ c s, raw c s → outcome s = none → ∃ l t, reviewStep program s policy l = .ok t :=
  Rule.reachable_effective
example : ∀ c s t l, raw c s → step program s l = .ok t → l.mode = .auto →
    stateRank Finale.weights t < stateRank Finale.weights s := Rule.reachable_descent

#print Rule.GameReach
#print Rule.Space.Safety.Progress
#print Rule.Friendly.Evidence.ReviewedProgress
#print axioms Rule.Invariant.installed_verify
#print axioms Rule.Installed.starts
#print axioms Rule.reachable_progress
#print axioms Rule.reachable_modes
#print axioms Rule.reachable_effective
#print axioms Rule.reachable_descent
#print axioms Rule.shrinking_questions
#print axioms Rule.Progress.letters_H
#print axioms Rule.Progress.tail_H
end Audit.Algebra
