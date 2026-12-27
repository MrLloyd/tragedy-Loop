import Rules.Certified
import Rules.Initialize
import Rules.DealSafetyReach

/-! 只对正式装配导出，无需调用者另交静态检查、初始类型或放置余量。 -/
namespace Rule.Installed
open Machine Space.Safety Space.Cost Round Invariant

theorem starts (c) : (∃ first, Flow.beginGame program extra c = .ok first) ↔
    ∃ r, Casting.decode c = .ok r ∧ Casting.Valid r :=
  start_iff (check_sound installed_library) c

theorem initial {c r} (legal : Casting.parse c = .ok r) :
    ∃ first, Flow.beginGame program extra c = .ok first ∧
    Complete program.schema (snapshot first) ∧ first.pc = pcAt "首队长" ∧ first.log = [] :=
  start_total (check_sound installed_library) legal

theorem progress_exact {c first s}
    (init : Flow.beginGame program extra c = .ok first) (reach : Reach program first s) :
    Progress program s ↔ Ready program s :=
  reachable_iff installed_verify (initial_full init) reach

theorem placement_progress {c first s k}
    (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) (pc : s.pc = pcAt k)
    (play : Deal.Evidence.Playing k) : Progress program s :=
  Deal.Evidence.reachable_placement installed_verify init reach pc play

end Rule.Installed
