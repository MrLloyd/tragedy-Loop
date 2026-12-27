import Rules.Installed
import Rules.FinaleCost
import Rules.Progress

/-! 以独立程序实际入口定义可达。制作是否合法由 starts 双向刻画。
    归纳闭包按原始边取，不要求历史选择通过审阅。 -/
namespace Rule
open Machine Round Space.Cost Invariant

def GameReach (c : Lean.Json) (s : State) : Prop :=
  ∃ first, Flow.beginGame program extra c = .ok first ∧ Reach program first s

theorem reachable_modes (c : Lean.Json) (s : State) (reachable : GameReach c s)
    (live : outcome s = none) :
    Space.Safety.Progress program s ∧ Space.Safety.Ready program s ∧
    Friendly.Evidence.ReviewedProgress s := by
  obtain ⟨_,init,h⟩ := reachable
  exact Progress.all_modes installed_verify init h live

theorem reachable_progress (c : Lean.Json) (s : State) (reachable : GameReach c s)
    (live : outcome s = none) : ∃ l t, step program s l = .ok t := by
  obtain ⟨_,_,pos,valid⟩ := (reachable_modes c s reachable live).1
  obtain ⟨l,mem⟩ := List.exists_mem_of_ne_nil _ pos
  exact ⟨l,(valid l).mp mem⟩

theorem reachable_effective (c : Lean.Json) (s : State) (reachable : GameReach c s)
    (live : outcome s = none) : ∃ l t, reviewStep program s policy l = .ok t := by
  obtain ⟨_,_,_,_,pos,_,valid⟩ := (reachable_modes c s reachable live).2.2
  obtain ⟨l,mem⟩ := List.exists_mem_of_ne_nil _ pos
  exact ⟨l,(valid l).mp mem⟩

theorem reachable_descent (c : Lean.Json) (s t : State) (l : Label) (_reachable : GameReach c s)
    (edge : step program s l = .ok t) (auto : l.mode = .auto) :
    stateRank Finale.weights t < stateRank Finale.weights s := Finale.round_descent edge auto

theorem shrinking_questions {c s l t} (reachable : GameReach c s)
    (here : s.pc = pcAt "判定") (edge : step program s l = .ok t) (next : t.pc = pcAt "答题") :
    Finale.Answers.countLeft t < Finale.Answers.countLeft s := by
  obtain ⟨_,init,h⟩ := reachable
  exact Finale.Answers.decline init h here edge next
    (Progress.eligible_reach init (.extend h edge) next (by decide))

end Rule
