import Rules.Position
import Rules.ProgressRevisitAccounts
import Rules.Reachability

/-! 整场终止。起点可为任一原始可达前缀。有效边直接取实装 reviewStep 的图。 -/
namespace Rule
open Machine Round Invariant

theorem effective_well_founded {c s} (reach : GameReach c s) : Acc Progress.Rest s := by
  obtain ⟨first,init,raw⟩ := reach
  exact Progress.accessible_within installed_verify init
    (fun _ path => Progress.reachable_within init path) raw

theorem effective_stuck_iff {c s} (reach : GameReach c s) :
    (¬ ∃ t, Progress.LocalEdge s t) ↔ ∃ w ws, outcome s = some (w::ws) := by
  constructor
  · intro stuck
    by_cases live : outcome s = none
    · obtain ⟨l,t,h⟩ := reachable_effective c s reach live
      exact False.elim (stuck ⟨t,l,h⟩)
    cases p : s.pc with
    | live _ _ => simp [outcome,p] at live
    | finish w ws => exact ⟨w,ws,by simp [outcome,p]⟩
  · rintro ⟨w,ws,done⟩ ⟨t,l,h⟩
    exact (terminal (p:=program) done).2 l t (reviewStep_iff.mp h).1

theorem effective_no_infinite {c} (run : Nat → State) (reach : GameReach c (run 0))
    (edges : ∀ i, Progress.LocalEdge (run i) (run (i+1))) : False :=
  Progress.no_infinite (effective_well_founded reach) edges

/-- 无法继续的短路径必须有胜者。对任意自然数索引的路径，只要求有后继时实际走一步。
    第一个终局以后的取值不受约束。 -/
theorem maximal_ends {c} (run : Nat → State) (reach : GameReach c (run 0))
    (maximal : ∀ i, (∃ t, Progress.LocalEdge (run i) t) →
      Progress.LocalEdge (run i) (run (i+1))) :
    ∃ n w ws, outcome (run n) = some (w::ws) ∧
      (∀ i < n, outcome (run i) = none ∧ Progress.LocalEdge (run i) (run (i+1))) ∧
      ¬ ∃ t, Progress.LocalEdge (run n) t := by
  have follow : ∀ i, GameReach c (run i) → outcome (run i) = none →
      Progress.LocalEdge (run i) (run (i+1)) := by
    intro i r live
    obtain ⟨l,t,edge⟩ := reachable_effective c _ r live
    exact maximal _ ⟨t,l,edge⟩
  have existsEnd : ∃ n, outcome (run n) ≠ none := by
    apply Classical.byContradiction
    intro h
    have live : ∀ i, outcome (run i) = none :=
      fun i => Classical.byContradiction fun neq => h ⟨i,neq⟩
    have visited : ∀ i, GameReach c (run i) := by
      intro i
      induction i with
      | zero => exact reach
      | succ i ih =>
        obtain ⟨l,h⟩ := follow i ih (live i)
        obtain ⟨first,init,past⟩ := ih
        exact ⟨first,init,.extend past (reviewStep_iff.mp h).1⟩
    exact effective_no_infinite run reach (fun i => follow i (visited i) (live i))
  obtain ⟨n,last⟩ := existsEnd
  suffices pick : ∀ j, outcome (run j) ≠ none →
      ∃ m, outcome (run m) ≠ none ∧ ∀ i < m, outcome (run i) = none by
    obtain ⟨m,done,before⟩ := pick n last
    have visited : ∀ i ≤ m, GameReach c (run i) := by
      intro i
      induction i with
      | zero => exact fun _ => reach
      | succ i ih =>
        intro hi
        have r := ih (by omega)
        obtain ⟨l,h⟩ := follow i r (before i hi)
        obtain ⟨first,init,past⟩ := r
        exact ⟨first,init,.extend past (reviewStep_iff.mp h).1⟩
    cases p : (run m).pc with
    | live _ _ => simp [outcome,p] at done
    | finish w ws =>
      have won : outcome (run m) = some (w::ws) := by simp [outcome,p]
      exact ⟨m,w,ws,won,fun i lt => ⟨before _ lt,follow i (visited i (by omega)) (before _ lt)⟩,
        (effective_stuck_iff (visited _ (Nat.le_refl _))).mpr ⟨w,ws,won⟩⟩
  intro j
  induction j using Nat.strongRecOn with
  | ind j smaller =>
    intro done
    by_cases early : ∃ i < j, outcome (run i) ≠ none
    · obtain ⟨i,lt,nonempty⟩ := early
      exact smaller i lt nonempty
    exact ⟨j,done,fun i lt => Classical.byContradiction (fun h => early ⟨i,lt,h⟩)⟩

theorem every_game_ends {c r} (legal : Casting.parse c = .ok r) :
    ∃ first, Flow.beginGame program extra c = .ok first ∧
      ∀ run : Nat → State, run 0 = first →
        (∀ i, (∃ t, Progress.LocalEdge (run i) t) → Progress.LocalEdge (run i) (run (i+1))) →
        ∃ n w ws, outcome (run n) = some (w::ws) ∧
          (∀ i < n, outcome (run i) = none ∧ Progress.LocalEdge (run i) (run (i+1))) ∧
          ¬ ∃ t, Progress.LocalEdge (run n) t := by
  obtain ⟨first,init,_⟩ := Installed.initial legal
  refine ⟨first,init,?_⟩
  intro run start h
  exact maximal_ends run ⟨first,init,by rw [start]; exact .initial⟩ h

end Rule
