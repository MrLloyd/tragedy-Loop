import Rules.PrefixLaws

namespace Audit.Algebra
open Rule Rule.Machine Rule.Round
example (c) : (∃ first, Flow.beginGame program extra c = .ok first) ↔
    ∃ r, Casting.decode c = .ok r ∧ Casting.Valid r := Installed.starts c

example {c r} (valid : Casting.parse c = .ok r) :
    ∃ s, Flow.beginGame program extra c = .ok s ∧ Invariant.Inv program s ∧
      ∀ t, Flow.beginGame program extra c = .ok t → t = s := Rule.History.launch valid

example (c s) : (∃ a, Flow.beginGame program extra c = .ok a ∧ Reach program a s) ↔
    ∃ a, Flow.beginGame program extra c = .ok a ∧
      replay program a (s.log.map Event.label) = .ok s := Rule.History.from_log c s

example (p) (a b : State) (empty : a.log = []) (path : Reach p a b)
    (i : Nat) (hi : i ≤ b.log.length) :
    ∃ t, replay p a ((b.log.take i).map Event.label) = .ok t ∧
      t.log = b.log.take i ∧ ∀ seat j, j ≤ i → observe t seat j = observe b seat j :=
  Rule.History.cut empty path i hi

example (c s) (h : ∃ a, Flow.beginGame program extra c = .ok a ∧ Reach program a s) :
    (enabled program s = .ok [] ↔ ∃ w, outcome s = some w) ∧
    ∀ l, (∃ ls, enabled program s = .ok ls ∧ l ∈ ls) ↔ ∃ u, step program s l = .ok u :=
  Rule.History.domain c s h

example (s : State) (seat : String) (i : Nat) (h : i ≤ s.log.length) :
    observe s seat i = some ((s.log.take i).flatMap (fun e => project seat e.messages)) := by
  simp [observe,h]

#print axioms Rule.History.launch
#print axioms Rule.History.from_log
#print axioms Rule.History.cut
#print axioms Rule.History.domain
#print axioms Rule.Machine.deterministic
#print axioms Rule.Machine.exclusive
#print axioms Rule.Machine.terminal
#print axioms Rule.Space.Safety.exact_event
#print axioms Rule.Protocol.StateView.read_append
end Audit.Algebra
