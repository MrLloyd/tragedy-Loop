import Rules.DriverReplay

namespace Audit.Algebra
open Rule Rule.Machine Rule.Driver

example (p s n) (h : normalize p s = .ok (some n)) (offset size : Nat) :
    (n.page offset size).map (fun l => dispatch p s l (some n)) =
    ((n.labels.map (step p s)).drop offset).take size :=
  successors_page h _ _

example (p s t js) (ok : run p s js false = .ok t) :
    ∃ labels, replay p s.state labels = .ok t.state ∧ labels.length = js.length ∧
      t.labels.toList = s.labels.toList ++ js ∧ t.config = s.config := explicit_exact ok

example (p s t js) (ok : run p s js true = .ok t) :
    run p s (t.labels.toList.drop s.labels.size) false = .ok t ∧
    inputsOnly (t.labels.toList.drop s.labels.size) = js := by
  obtain ⟨a,b,_⟩ := expanded_replay ok
  exact ⟨a,b⟩

#print axioms Rule.Driver.successors_page
#print axioms Rule.Driver.pages_join
#print axioms Rule.Driver.explicit_exact
#print axioms Rule.Driver.expanded_replay
end Audit.Algebra
