import Rules.EventSourceList

namespace Rule.Source
open Casting Space.Cost Space.Safety Machine Event.Evidence Death Invariant

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def startOK (n : Node) :=
  frame n "eventStart" || preReset n "eventStart" (.n 0) ||
    has n "eventStart" (E.field .past "loop").size

theorem starts : Round.program.nodes.all startOK = true := by decide +kernel

theorem start_bound {s u l} (full : Complete Round.program.schema (snapshot s))
    (edge : step Round.program s l = .ok u) (prior : nat s.now "eventStart" ≤ s.log.length) :
    nat u.now "eventStart" ≤ s.log.length := by
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
  obtain ⟨_,_,m,_⟩ := normalized_offer norm
  obtain ⟨env,_,bound,_⟩ := executed_event run
  have valid := List.all_eq_true.mp starts n.node m
  simp only [startOK,Bool.or_eq_true] at valid
  rcases valid with (fixed|reset)|w
  · rw [nat,same_field run fixed]; exact prior
  · simp [nat,cleared run reset]
  · obtain ⟨mid,ids,r,read,e,look⟩ := committed full m run bound w
    rw [time_exact read.frozen] at e
    cases e
    simp [nat,look]

theorem reachable_prefix {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) :
    nat s.now "eventStart" ≤ s.log.length ∧ PriorOnly s := by
  induction reachable with
  | initial =>
    have seed : first.now.lookup "eventStart" = some (.n 0) :=
      initial_field init (by decide) (by decide +kernel) rfl
    simp [nat,seed,PriorOnly,(Finale.initial_control init).1]
  | @extend s u l prev edge ih =>
    have bound := start_bound (Invariant.reachable_layout init prev).1 edge ih.1
    obtain ⟨_,_,_,run⟩ := edge_iff.mp edge
    obtain ⟨_,msgs,_,eq⟩ := executed_event run
    constructor
    · rw [eq,List.length_append,List.length_singleton]
      exact Nat.le_succ_of_le bound
    · intro i ev at_i
      rw [eq] at at_i
      by_cases early : i < s.log.length
      · rw [List.getElem?_append_left early] at at_i
        exact ih.2 i ev at_i
      · rw [List.getElem?_append_right (Nat.le_of_not_lt early)] at at_i
        cases diff : i - s.log.length with
        | zero =>
          rw [diff] at at_i
          cases at_i
          have old := (reachable_used init (Reach.extend prev edge)).1
          exact ⟨Nat.le_trans bound (Nat.le_of_not_lt early),old⟩
        | succ k => simp [diff] at at_i

theorem reachable_prior {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) : PriorOnly s :=
  (reachable_prefix init reachable).2

end Rule.Source
