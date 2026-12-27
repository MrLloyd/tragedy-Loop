import Rules.Position
import Rules.Inactive
import Rules.ZoneHand
import Rules.Pending
import Rules.ProgressCursor
import Rules.EventStockGraph
import Rules.EventSourcePrior
import Rules.Reachability

namespace Rule.Invariant
open Machine Round Space.Cost

theorem of_stock {c first s} (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) (stock : Stock s.now) : H program s := by
  obtain ⟨layout,tape⟩ := reachable_layout init reach
  exact ⟨⟨layout,Absence.reachable_inactive init reach,Event.Evidence.reachable_segments init reach,
    Rule.Position.reachable_position init reach,stock,Zone.reachable_deal init reach,
    Progress.clock_H installed_verify init reach,Progress.letters_H init reach,
    Progress.cursor_H installed_verify init reach,Source.reachable_prior init reach,
    (Source.reachable_used init reach).1⟩,tape,Zone.reachable_reserves init reach,
    Agree.pending init reach,Progress.tail_H init reach⟩

theorem initial_H {c r} (legal : Casting.parse c = .ok r) :
    ∃ first, Flow.beginGame program extra c = .ok first ∧ H program first ∧
      first.pc = pcAt "首队长" ∧ first.log = [] := by
  obtain ⟨first,init,_,here,log⟩ := Installed.initial legal
  exact ⟨first,init,of_stock init .initial (Ledger.first_stock init).stock,here,log⟩

end Rule.Invariant
