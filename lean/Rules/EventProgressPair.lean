import Rules.EventProgressDomain
import Rules.Fixed

namespace Rule.Event.Evidence
open Casting Machine Space.Cost Space.Safety

def atKey (p : Program) (k : String) := p.nodes.filter (·.key == k)
theorem listed {p : Program} {k : String} {n : Node} {s : State}
    (here : n.key = k) (on : Active p s n) : n ∈ atKey p k :=
  List.mem_filter.mpr ⟨on.1,beq_iff_eq.mpr here⟩

structure Duo (p : Program) (k : String) where
  run : Node
  pick : Node
  t : Ty
  table : String
  label : String
  rows : atKey p k = [run,pick]
  same : run.point = pick.point
  auto : run.offer = .auto
  offer : pick.offer = .select (Joint.audience t (expr table)) (Joint.menu label (expr table))
  empty : run.guard = Casting.empty (Joint.audience t (expr table))
  yes : pick.guard = no run.guard
  leave : ∃ a, run.effect.exits = Flow.next a
  commit : ∃ a, pick.effect.exits = Flow.next a

theorem paired_progress {p s k} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (pc : s.pc = pcAt k)
    (g : Duo p k) : Progress p s := by
  apply by_node verified full pc (decided_pair verified full g.rows g.same (.inl g.yes))
  · intro n here on
    have row := listed here on
    rw [g.rows] at row
    rcases List.mem_cons.mp row with rfl | e
    · exact usable_auto g.auto
    · rw [List.mem_singleton] at e
      subst n
      exact menu_usable g.offer (by rw [← g.empty,← g.yes]; exact on.2)
  · intro n here on
    have row := listed here on
    rw [g.rows] at row
    rcases List.mem_cons.mp row with rfl | e
    · obtain ⟨a,h⟩ := g.leave
      exact connect_next h
    · rw [List.mem_singleton] at e
      subst n
      obtain ⟨a,h⟩ := g.commit
      exact connect_next h

def atRow (k : String) (i : Nat) :=
  ((atKey Round.program k)[i]?).getD (Flow.std "" 0 [] Flow.silent [])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
def nine : Duo Round.program "九参数" := by
  refine ⟨atRow "九参数" 0,atRow "九参数" 1,Dusk.amountT,"G9.强制积","强制",?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | rfl | exact ⟨"九强制提交",rfl⟩

def rowsAt (key : String) (point : Nat) (after : String) := Dusk.triggerNodes key point after
def headAt (key : String) (point : Nat) (after : String) (n : Nat) :=
  ((rowsAt key point after)[n]?).getD (Flow.std "" 0 [] Flow.silent [])
structure Trigger (p : Program) (key : String) (pt : Nat) (after : String) : Prop where
  current : atKey p key = (rowsAt key pt after).take 2
  later : atKey p (key ++ "再") = (rowsAt key pt after).drop 4

def trigger_duo {p key pt after} (h : Trigger p key pt after) : Duo p key :=
  ⟨headAt key pt after 0,headAt key pt after 1,seqT Deal.countT,"AHR.I6/选择","死亡后续",
    h.current,rfl,rfl,rfl,rfl,rfl,⟨key ++ "尾",rfl⟩,⟨key ++ "提交",rfl⟩⟩

theorem again_progress {p s key pt after} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (pc : s.pc = pcAt (key ++ "再"))
    (g : Trigger p key pt after) : Progress p s := by
  let n := headAt key pt after 4
  have only : atKey p (key ++ "再") = [n] := g.later
  apply by_node verified full pc (decided_single only rfl)
  · intro n' here on
    have row := listed here on
    rw [only,List.mem_singleton] at row
    subst n'
    have shape : n.offer = .select History.author (collect "移动选择" (Death.words ["放弃","移动"])
        Round.optionT ((v "移动选择").pair Dusk.noTags)) := rfl
    exact usable_select shape positive_lit (positive_collect (by decide) positive_lit)
  · intro n' here on
    have row := listed here on
    rw [only,List.mem_singleton] at row
    subst n'
    exact connect_fork (g := lt (.n 1) (f "sermons")) (a := .unit ⟨key ++ "再",[]⟩)
      (b := .unit ⟨after,[]⟩) verified full on.1 rfl

def triggers : List (String × Nat × String) :=
  [("任意死时",109,"任意完成"),("异界死时",216,"友好后段"),("友好死时",222,"友好返回"),
   ("妹妹外层死时",222,"妹妹外层返回"),("九附身死时",503,"九附身尾"),("九强制死时",510,"九强制完成")] ++
  (List.range stageCount).map (fun i => (address "七死时" i,312,address "七返回" i))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem actual_triggers (k pt after) (mem : (k,pt,after) ∈ triggers) :
    Trigger Round.program k pt after := by
  have keys : triggers =
      [("任意死时",109,"任意完成"),("异界死时",216,"友好后段"),("友好死时",222,"友好返回"),
       ("妹妹外层死时",222,"妹妹外层返回"),("九附身死时",503,"九附身尾"),("九强制死时",510,"九强制完成"),
       ("七死时",312,"七返回"),("七死时/2",312,"七返回/2"),("七死时/3",312,"七返回/3"),
       ("七死时/4",312,"七返回/4"),("七死时/5",312,"七返回/5"),("七死时/6",312,"七返回/6")] := rfl
  rw [keys] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h
  all_goals obtain ⟨rfl,rfl,rfl⟩ := h; constructor <;> rfl

end Rule.Event.Evidence
