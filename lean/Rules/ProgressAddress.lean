import Rules.ProgressTail
import Finite.Event
namespace Rule.Progress
open Casting Machine Rule.Space Rule.Space.Cost Rule.Space.Safety

theorem simple {s k n} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt k)
    (only : rows k = [n]) (one : n.guard = .b true) (idle : n.offer = .auto)
    (route : n ∈ Round.program.nodes → Connections Round.program s n) :
    Safety.Progress Round.program s := by
  apply by_node verified full pc (decided_single only one)
  · intro m here on
    have mem := listed here on
    rw [only,List.mem_singleton] at mem
    subst m
    exact usable_auto idle
  · intro m here on
    have mem := listed here on
    rw [only,List.mem_singleton] at mem
    subst m
    exact route on.1

def dayTails : List (String × Nat × String) :=
  [("七步尾",58,"事件尾"),("五步尾",36,"五任意"),("六步尾",40,"六友好"),
   ("事件步尾",44,"进入交替"),("九步尾",47,"九任意"),("日末步尾",49,"换日")]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem tail_rows {k p next} (hit : (k,p,next) ∈ dayTails) :
    rows k = [Round.stepTail k p (Flow.next next)] := by
  simp only [dayTails,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> rfl

def tailKeys := dayTails.map Prod.fst

theorem day_tails {s k} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt k)
    (keys : k ∈ tailKeys) : Safety.Progress Round.program s := by
  obtain ⟨⟨_,p,next⟩,hit,rfl⟩ := List.mem_map.mp keys
  apply simple verified full pc (tail_rows hit) rfl rfl
  intro mem
  exact daily_tail (winner := .call "LL.验锁" (f "phase")) (demand := Stock.anyDemand)
    (a := .unit ⟨"轮末",[]⟩) (b := .unit ⟨next,[]⟩) verified full mem rfl

def returned := (List.range 6).map (Event.address "七返回")
def continued := (List.range 5).map (Event.address "七续")

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem return_rows {i} (hit : i < 6) :
    rows (Event.address "七返回" i) = [Event.returning i] := by
  have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem continue_rows {i} (hit : i < 5) :
    rows (Event.address "七续" i) = [Event.continuing i] := by
  have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases small with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem event_return {s k} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt k)
    (keys : k ∈ returned) : Safety.Progress Round.program s := by
  obtain ⟨i,hit,rfl⟩ := List.mem_map.mp keys
  apply simple verified full pc (return_rows (List.mem_range.mp hit)) rfl rfl
  intro mem
  exact guard_four (x := Event.more) (nx := no Event.more)
    (y := Event.called) (ny := no Event.called) (z := Event.done)
    (a := .unit ⟨Event.address "七续" i,[]⟩) (b := .unit ⟨"友好续成",[]⟩)
    (c := .unit ⟨"七完成后",[]⟩) (d := .unit ⟨"七现象",[]⟩)
    verified full mem (.inr rfl) (.inr rfl) rfl

theorem event_continue {s k} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt k)
    (keys : k ∈ continued) : Safety.Progress Round.program s := by
  obtain ⟨i,hit,rfl⟩ := List.mem_map.mp keys
  have bound := List.mem_range.mp hit
  apply simple verified full pc (continue_rows bound) rfl rfl
  intro mem
  apply guard_three (x := no Event.stop) (nx := Event.stop)
    (y := Event.called) (ny := no Event.called)
    (a := .unit ⟨Event.address "七段" (i+1),[]⟩) (b := .unit ⟨"友好续成",[]⟩)
    (c := .unit ⟨"七现象",[]⟩) verified full mem (.inl rfl) (.inr rfl)
  have size : i + 1 < Event.stageCount := by
    rw [Event.catalogue_checked.2.2.2.2.1]
    omega
  simp only [Event.continuing,if_pos size]
  rfl

end Rule.Progress
