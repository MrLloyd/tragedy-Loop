import Rules.ReachableInvariant

namespace Audit.Algebra
open Rule Rule.Machine Rule.Round Rule.Space.Cost

def fromStart (c : Lean.Json) (s : State) :=
  ∃ first, Flow.beginGame program extra c = .ok first ∧ Reach program first s

example : ∀ c s, fromStart c s → Invariant.H program s := Rule.reachable_H
example : ∀ c s, fromStart c s → Invariant.Inv program s := Rule.reachable_inv
example : ∀ c r, Casting.parse c = .ok r →
    ∃ first, Flow.beginGame program extra c = .ok first ∧
      ∀ s, Reach program first s → Invariant.H program s := fun _ _ => Rule.legal_prefix

example (c s) (raw : fromStart c s) :
    Space.Safety.Complete program.schema (snapshot s) ∧ Invariant.Inactive s.now ∧
    Invariant.StageBounds s.now ∧ Invariant.Position s.now ∧ Invariant.Stock s.now ∧
    Invariant.DealState s.now ∧ Invariant.Clock s.now ∧ Invariant.Letters s.now ∧
    Invariant.CursorValid program s ∧ Invariant.PriorOnly s ∧
    (Invariant.items s.now "used").Nodup ∧ Tape (graph program) (pcAt "首队长") s.log s.pc ∧
    Invariant.Reserves s ∧ Invariant.Pending s ∧ Invariant.Tail s := by
  have h := Rule.reachable_H c s raw
  exact ⟨h.layout,h.inactive,h.segments,h.position,h.stock,h.deal,h.clock,h.letters,h.cursor,
    h.references,h.once,h.tape,h.resources,h.pending,h.tail⟩

#print Rule.GameReach
#print Rule.Machine.Reach
#print axioms Rule.Invariant.initial_H
#print axioms Rule.Position.reachable_position
#print axioms Rule.Absence.reachable_inactive
#print axioms Rule.Ledger.reachable_stock
#print axioms Rule.legal_prefix
#print axioms Rule.reachable_H
#print axioms Rule.reachable_inv
end Audit.Algebra
