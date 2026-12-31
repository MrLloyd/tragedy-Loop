import Protagonist.ScheduleProtocol
import Protagonist.FrontierTrace
import Protagonist.Projection

-- 逐项检查原位、消费及跨版义务，以及实际入口的回滚与全称覆盖。
#print axioms Joint.Init.validated_eq
#print axioms Joint.Init.compute_eq
#print axioms Joint.Init.screenedFetch_eq
#print axioms Joint.CastFilter.invalid_empty
#print axioms Joint.Session.rootChoice_spec
#print axioms Joint.Session.recover_perm
#print axioms Joint.Session.outstanding_sorted
#print axioms Joint.Session.recover_new
#print axioms Joint.Session.resume_recovery
#print axioms Joint.Session.resume_old
#print axioms Joint.Session.resume_budget
#print axioms Joint.Session.Paid.prior_at
#print axioms Joint.Session.Paid.recheck_at
#print axioms Joint.Session.resume_new_at
#print axioms Joint.Session.advance_paid
#print axioms Joint.Session.run_paid
#print axioms Joint.Session.deferred_rechecked
#print axioms Joint.ScheduleProtocol.handle_change
#print axioms Joint.ScheduleProtocol.run_account
#print axioms Joint.ScheduleProtocol.request_invalid
#print axioms Joint.ScheduleProtocol.request_temporary
#print axioms Joint.ScheduleProtocol.requests_valid
#print axioms Joint.ScheduleProtocol.live_resume
#print axioms Joint.FrontierTrace.Trace.once
#print axioms Joint.FrontierTrace.Trace.rejected_once
#print axioms Joint.Session.visit_ok
#print axioms Joint.Session.eventual_hit
#print axioms Joint.Session.history_union_iff
#print axioms Joint.Session.key_union_iff
