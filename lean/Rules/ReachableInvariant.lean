import Rules.Preservation
import Rules.RequestGraph
import Rules.PowerRequests
import Rules.FriendlyRequests

namespace Rule
open Machine Round Space.Cost Invariant

namespace Ledger
/-- 从原始边反演实收的每一批请求。按产生者证明位置及护卫预算，不另筛选边。 -/
theorem reachable_stock {c first s}
    (init : Flow.beginGame program extra c = .ok first) (reach : Reach program first s) :
    Ledger.Ready s.now := by
  have pos := fun (x : State) (r : Reach program first x) => Rule.Position.reachable_position init r
  have scope := fun (x : State) (r : Reach program first x) => active_scope init r (pos _ r)
  induction reach with
  | initial => exact first_stock init
  | extend prev edge ih =>
    obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
    obtain ⟨_,_,m,_⟩ := normalized_offer norm
    obtain ⟨_,_,bound,_⟩ := executed_event run
    have pc := Event.Evidence.pc_key init prev norm
    apply token_step (reachable_layout init prev).1 m run bound ih
    apply generated_requests init prev pos m pc
    intro here b read
    change n.node.key ∈ powerBills ++ friendlyBills at here
    rcases List.mem_append.mp here with powers|friends
    · exact power_ready installed_verify init prev ih scope ⟨_,powers,pc⟩ read
    · exact friendly_ready installed_verify init prev ih scope ⟨_,friends,pc⟩ read

end Ledger

theorem reachable_H (c : Lean.Json) (s : State) (reach : GameReach c s) :
    H program s := by
  obtain ⟨first,init,path⟩ := reach
  exact of_stock init path (Ledger.reachable_stock init path).stock

theorem reachable_inv (c : Lean.Json) (s : State) (reach : GameReach c s) :
    Inv program s := full_projection (reachable_H c s reach)

theorem legal_prefix {c r} (legal : Casting.parse c = .ok r) :
    ∃ first, Flow.beginGame program extra c = .ok first ∧
      ∀ s, Reach program first s → H program s := by
  obtain ⟨first,init,_⟩ := initial_H legal
  exact ⟨first,init,fun _ path => reachable_H c _ ⟨first,init,path⟩⟩

end Rule
