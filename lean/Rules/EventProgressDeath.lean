import Rules.EventProgressPair

namespace Rule.Event.Evidence
open Casting Machine Space.Cost Space.Safety

def pairedKeys := "九参数" :: triggers.flatMap (fun row => [row.1,row.1 ++ "再"])

theorem reachable_pair {c first s k} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pc : s.pc = pcAt k) (keys : k ∈ pairedKeys) :
    Progress Round.program s := by
  have full := (Invariant.reachable_layout init reachable).1
  rcases List.mem_cons.mp keys with rfl|mem
  · exact paired_progress verified full pc nine
  obtain ⟨⟨name,pt,after⟩,h,sub⟩ := List.mem_flatMap.mp mem
  have actual := actual_triggers _ _ _ h
  change k ∈ [name,name ++ "再"] at sub
  rcases List.mem_cons.mp sub with e|e
  · subst k
    exact paired_progress verified full pc (trigger_duo actual)
  · rw [List.mem_singleton] at e
    subst k
    exact again_progress verified full pc actual

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
theorem virtual_progress {s} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt "七虚位") :
    Progress Round.program s := by
  let n := atRow "七虚位" 0
  have only : atKey Round.program "七虚位" = [n] := rfl
  apply by_node verified full pc (decided_single only rfl)
  · intro n' here on
    have row := listed here on
    rw [only,List.mem_singleton] at row
    subst n'
    exact virtual_usable rfl
  · intro n' here on
    have row := listed here on
    rw [only,List.mem_singleton] at row
    subst n'
    exact connect_next (b := .unit ⟨"七段",[]⟩) rfl

end Rule.Event.Evidence
