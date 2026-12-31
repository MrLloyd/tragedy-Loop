import Protagonist.Main
import Protagonist.EntryCoverage
import Protagonist.CastPlot
import Protagonist.IntervalComplete
import Protagonist.IntervalStamp

open Joint

example : main = serve := rfl

#print axioms Joint.Support.Factor.row_iff
#print axioms Joint.Support.Factor.scope_ok
#print axioms Joint.Support.Factor.unique
#print axioms Joint.Support.Network.stable
#print axioms Joint.Support.Network.survives
#print axioms Joint.Support.Network.strengthen_safe
#print axioms Joint.Support.Network.support_iff
#print axioms Joint.PartialRead.success
#print axioms Joint.FirstSupport.first
#print axioms Joint.FirstSupport.agrees
#print axioms Joint.CastFilter.invalid_empty
#print axioms Joint.CastStage.local_kept
#print axioms Joint.CastStage.calendar_kept
#print axioms Joint.CastStage.path_kept
#print axioms Joint.CastStage.atPage_eq
#print axioms Joint.CastStage.decode_address
#print axioms Joint.CastStage.keep_decoded
#print axioms Joint.CastStage.panel_branch
#print axioms Joint.CastStage.select_kept
#print axioms Joint.CastStage.public_kept
#print axioms Joint.CastStage.select_sound
#print axioms Joint.CastWire.decoded_row
#print axioms Joint.CastWire.support
#print axioms Joint.CastStage.selection
#print axioms Joint.CastStage.quiet_fs
#print axioms Joint.CastStage.initial_iff
#print axioms Joint.CastStage.before_trigger
#print axioms Joint.CastStage.extra_options
#print axioms Joint.CastStage.weaken_choice
#print axioms Joint.CastStage.full_choice_iff
#print axioms Joint.CastStage.fs_reads_iff
#print axioms Joint.RawSupport.extends_initial
#print axioms Joint.RawSupport.slots_valid
#print axioms Joint.RawSupport.original
#print axioms Joint.RawSupport.empty
#print axioms Joint.RawSupport.stable
#print axioms Joint.Session.rootChoice_spec
#print axioms Joint.EffectSupport.exact_effect
#print axioms Joint.Interval.changes_eq
#print axioms Joint.Interval.link_of_execute
#print axioms Joint.Interval.demand_of_resolve
#print axioms Joint.Interval.forced_value
#print axioms Joint.Interval.scan_at
#print axioms Joint.Interval.scan_mem
#print axioms Joint.Interval.consistent_of_execute
#print axioms Joint.Interval.ordered_mem
#print axioms Joint.Interval.extend_of_execute
#print axioms Joint.Interval.anyChoice_of_execute
#print axioms Joint.Interval.zero_necessary
#print axioms Joint.Interval.back_necessary
#print axioms Joint.Interval.supported
#print axioms Joint.Interval.scan_sound
#print axioms Joint.Interval.ordered_iff
#print axioms Joint.Interval.from_value
#print axioms Joint.Interval.back_branch
#print axioms Joint.Interval.actual_span
#print axioms Joint.Interval.strict_height
#print axioms Joint.Interval.Same.back_eq
#print axioms Joint.Interval.back_sound
#print axioms Joint.Interval.open_kept
#print axioms Joint.Interval.back_iff
#print axioms Joint.Interval.keep_iff
#print axioms Joint.Frontier.complete_row
#print axioms Joint.Frontier.reuse_empty
#print axioms Joint.Frontier.repeat_batch
#print axioms Joint.Frontier.remaining_complete
#print axioms Joint.Frontier.remaining_legal
#print axioms Joint.Frontier.gap_of_missing
#print axioms Joint.Frontier.fast_spent
#print axioms Joint.Frontier.batch_mark
#print axioms Joint.Frontier.advance_mark
#print axioms Joint.Frontier.Good.marked
#print axioms Joint.Frontier.Good.refresh
#print axioms Joint.Frontier.Good.partition
#print axioms Joint.Frontier.Good.wave_good
#print axioms Joint.Frontier.Good.complete
#print axioms Joint.per_history
#print axioms Joint.report_iff
#print axioms Joint.EntryCoverage.requests
#print axioms Joint.EntryCoverage.live
#print axioms Joint.EntryCoverage.reply
#print axioms Joint.EntryCoverage.Continuation.steps
#print axioms Joint.EntryCoverage.actual
#print axioms Joint.EntryCoverage.same_history
