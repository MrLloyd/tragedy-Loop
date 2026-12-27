import Rules.EventProgressTruth
import Finite.Event

namespace Rule.Event.Evidence
open Casting Machine Space.Cost Space.Safety

def chosenAt (i n : Nat) := ((choosing i)[n]?).getD (Flow.std "" 0 [] Flow.silent [])
def accepted (p : Program) (s : State) (n : Node) :=
  yes (eval p.library (restrict p.schema n.point (snapshot s)) [] n.guard)

theorem decide_three {p s k a b c}
    (rows : atKey p k = [a,b,c])
    (hit : OneOf (accepted p s a) (accepted p s b) (accepted p s c)) : Decided p s k := by
  change ∃ _, (atKey p k).filter (accepted p s) = [_]
  rcases hit with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩ <;> simp [rows,x,y,z]

theorem stage_progress {p s k i} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (pc : s.pc = pcAt k)
    (rows : atKey p k = choosing i) : Progress p s := by
  let a := chosenAt i 0
  let b := chosenAt i 1
  let c := chosenAt i 2
  have actual : atKey p k = [a,b,c] := rows
  apply by_node verified full pc
  · have hc := guard_value verified full actual (n := c) (by simp)
    have ha := guard_value verified full actual (n := a) (by simp)
    have h : OneOf (accepted p s c) (accepted p s a) (accepted p s b) :=
      decided_three (x := isolated) (nx := no isolated) (y := empty seatsHere)
        (ny := no (empty seatsHere)) (.inr rfl) (.inr rfl) hc ha
    apply decide_three actual
    rcases h with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
    · exact .inr (.inr ⟨y,z,x⟩)
    · exact .inl ⟨y,z,x⟩
    · exact .inr (.inl ⟨y,z,x⟩)
  · intro n here on
    have mem := listed here on
    rw [actual] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact usable_auto rfl
    · exact menu_usable (k := table.key) (title := "事件参数") (t := impactT) rfl
        (yes_both (x := no isolated) (y := no (empty seatsHere)) on.2).2
    · exact isolation_usable rfl
  · intro n here on
    have mem := listed here on
    rw [actual] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> exact connect_next (b := .unit ⟨address "七提交" i,[]⟩) rfl

def stageKeys := (List.range stageCount).map (address "七段")
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem stage_rows (i : Nat) (hi : i < stageCount) :
    atKey Round.program (address "七段" i) = choosing i := by
  rw [catalogue_checked.2.2.2.2.1] at hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem reachable_stage {c first s k} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pc : s.pc = pcAt k) (keys : k ∈ stageKeys) :
    Progress Round.program s := by
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp keys
  exact stage_progress verified (Invariant.reachable_layout init reachable).1 pc
    (stage_rows i (List.mem_range.mp mem))

end Rule.Event.Evidence
