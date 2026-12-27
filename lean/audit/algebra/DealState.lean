import Rules.ZoneHand

namespace Audit.Algebra
open Rule Rule.Space.Cost Rule.Machine Rule.Round Rule.Invariant

example : ∀ config first s, Flow.beginGame program extra config = .ok first →
    Reach program first s → DealState s.now := fun _ _ _ init path =>
  Zone.reachable_deal init path

example : ∀ config first s, Flow.beginGame program extra config = .ok first →
    Reach program first s → Reserves s := fun _ _ _ init path =>
  Zone.reachable_reserves init path

example : ∀ config first s k, Flow.beginGame program extra config = .ok first →
    Reach program first s → s.pc = pcAt k → Deal.Evidence.Playing k →
    Space.Safety.Progress program s := fun _ _ _ _ init path pc k =>
  Deal.Evidence.reachable_placement installed_verify init path pc k

#print axioms Rule.Zone.checked
#print axioms Rule.Zone.reachable_leader
#print axioms Rule.Zone.play_trace
#print axioms Rule.Zone.traced
#print axioms Rule.Zone.reachable_deal
#print axioms Rule.Zone.reachable_reserves
#print axioms Rule.Agree.pending
end Audit.Algebra
