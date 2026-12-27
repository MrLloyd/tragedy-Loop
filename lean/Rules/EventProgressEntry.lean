import Rules.EventProgressStage
import Rules.EventProgressDeath

namespace Rule.Event.Evidence
open Casting Machine Space.Cost Space.Safety

theorem starting_exit {p s n d} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (mem : n ∈ p.nodes)
    (shape : n.effect.exits = initialExits d) : Connections p s n := by
  obtain ⟨_,checked⟩ := verify_checked verified mem
  apply connect checked full
  intro env fit
  have first := checked_eval checked full fit
    (checked.exits.2 (no (predicted d)) (Flow.jump "事件尾")
      (by rw [shape];exact List.mem_cons_self ..)).1
  have second := checked_eval checked full fit
    (checked.exits.2 (both (predicted d) areaSelectable) (Flow.jump "七虚位")
      (by rw [shape];exact List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
  have hit := decided_three (nx := predicted d) (ny := no areaSelectable)
    (.inl rfl) (.inr rfl) first second
  unfold ExitReady exits
  rcases hit with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩ <;>
    simp only [shape,initialExits,List.filter_cons,List.filter_nil,x,y,z,
      Bool.false_eq_true,if_false,if_true] <;> exact ⟨_,_,rfl,trivial⟩

def entryAt (i : Nat) := (opening[i]?).getD (Flow.std "" 0 [] Flow.silent [])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem entry_rows : atKey Round.program "七事件" = [entryAt 0,entryAt 1,entryAt 2] := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem entry_view (s : Snapshot) :
    restrict Round.program.schema 300 s = restrict Round.program.schema 301 s :=
  same_view (by unfold Registered; decide) (by unfold Registered; decide) s

theorem entry_decided {s} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) : Decided Round.program s "七事件" := by
  apply decide_three entry_rows
  have h := guard_value verified full entry_rows (n := entryAt 0) (by simp)
  have j := guard_value verified full entry_rows (n := entryAt 1) (by simp)
  change Returns (eval Round.program.library (restrict Round.program.schema 300 (snapshot s))
      [] Stock.blankDay) .bit at h
  have point : (entryAt 0).point = 300 := rfl
  rw [entry_view] at h
  unfold accepted
  rw [point,entry_view]
  exact decided_three (nx := no Stock.blankDay) (y := no detectiveChoice)
    (ny := detectiveChoice) (.inr rfl) (.inl rfl) h j

theorem entry_progress {s} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt "七事件") :
    Progress Round.program s := by
  apply by_node verified full pc (entry_decided verified full)
  · intro n here on
    have mem := listed here on
    rw [entry_rows] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact usable_auto rfl
    · exact usable_auto rfl
    · exact zone_usable rfl
  · intro n here on
    have mem := listed here on
    rw [entry_rows] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact connect_next (b := .unit ⟨"事件尾",[]⟩) rfl
    · exact starting_exit (d := detectiveOrigin) verified full on.1 rfl
    · exact starting_exit (d := Flow.x) verified full on.1 rfl

end Rule.Event.Evidence
