import Rules.EventProgressDusk

namespace Rule.Event.Evidence
open Machine Space.Cost Space.Safety

def eventKeys := "七事件" :: "七虚位" :: "九强制" :: (stageKeys ++ pairedKeys)

theorem reachable_event {c first s k} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pc : s.pc = pcAt k) (keys : k ∈ eventKeys) :
    Progress Round.program s := by
  have full := (Invariant.reachable_layout init reachable).1
  simp only [eventKeys,List.mem_cons,List.mem_append] at keys
  rcases keys with rfl|rfl|rfl|stages|pairs
  · exact entry_progress verified full pc
  · exact virtual_progress verified full pc
  · exact dusk_progress verified full pc
  · exact reachable_stage verified init reachable pc stages
  · exact reachable_pair verified init reachable pc pairs

end Rule.Event.Evidence
