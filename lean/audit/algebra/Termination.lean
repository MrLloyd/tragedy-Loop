import Rules.Termination

/-! 直接对外层有效单步量化。验收不借用内部预算、H、阶段入口或审阅通过的历史作为前提。 -/
namespace Audit.Algebra
open Rule Rule.Machine Rule.Round Rule.Space.Cost

def acts (s t : State) := ∃ l, reviewStep program s policy l = .ok t

example : ∀ c s, (∃ first, Flow.beginGame program extra c = .ok first ∧ Reach program first s) →
    ((¬ ∃ t, acts s t) ↔ ∃ w ws, outcome s = some (w::ws)) :=
  fun _ _ h => Rule.effective_stuck_iff h

example : ∀ c first (run : Nat → State), Flow.beginGame program extra c = .ok first →
    Reach program first (run 0) → (∀ i, acts (run i) (run (i+1))) → False :=
  fun _ _ run init past => Rule.effective_no_infinite run ⟨_,init,past⟩

example : ∀ c r, Casting.parse c = .ok r →
    ∃ first, Flow.beginGame program extra c = .ok first ∧
      ∀ run : Nat → State, run 0 = first →
        (∀ i, (∃ t, acts (run i) t) → acts (run i) (run (i+1))) →
        ∃ n w ws, outcome (run n) = some (w::ws) ∧
          (∀ i < n, outcome (run i) = none ∧ acts (run i) (run (i+1))) ∧
          ¬ ∃ t, acts (run n) t :=
  fun _ _ h => Rule.every_game_ends h

#print Rule.Progress.LocalEdge
#print axioms Rule.effective_well_founded
#print axioms Rule.effective_stuck_iff
#print axioms Rule.effective_no_infinite
#print axioms Rule.every_game_ends
end Audit.Algebra
