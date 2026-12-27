import Rules.EventProgressStage
import Space.SafetyWrite
import Finite.EventCapacity

/-! 核对实际程序的全部出口。预算按已执行段数编号，进入提交和死时
    使用同一份余列。仅末次返回的 more 能进入末次续行。 -/
namespace Rule.Event.Evidence
open Casting Space.Cost Space.Safety Machine

inductive Visit where
  | outside
  | stage (consumed : Nat)
  | commit (i : Nat)
  | pending (i : Nat)
  | overflow
  deriving DecidableEq, Repr

def positions (i : Nat) : List (String × Visit) :=
  let die := address "七死时" i
  [(address "七段" i,.stage i),(address "七提交" i,.commit i),
   (die,.pending i),(die ++ "提交",.pending i),(die ++ "尾",.pending i),
   (die ++ "再",.pending i),(address "七返回" i,.pending i),
   (address "七续" i,if i+1 < stageCount then .stage (i+1) else .overflow)]

def visit (k : String) :=
  ((("七虚位",Visit.stage 0)::(List.range stageCount).flatMap positions).lookup k).getD .outside

def fuel : Visit → Option Nat
  | .stage i => some i
  | .commit i | .pending i => some (i+1)
  | _ => none

def frame (n : Node) (k : String) :=
  !((n.effect.pre ++ n.effect.patch).map Prod.fst).contains k

def sourceOK (n : Node) : Visit → Bool
  | .outside => true
  | .stage i =>
    (i == 0 && ((n.key == "七事件" && n.point == 301) || n.key == "七调用")) ||
    (fuel (visit n.key) == some i && frame n "eventTracks")
  | .commit i => decide (i < stageCount) && n.key == address "七段" i
  | .pending i =>
    ((visit n.key == .commit i) || (visit n.key == .pending i)) &&
      frame n "eventTracks" && frame n "tailSegments"
  | .overflow => n.key == address "七返回" 5

def arcsOK (n : Node) := n.effect.exits.all fun e =>
  match Space.Cost.target e.2 with
  | .jump key => sourceOK n (visit key)
  | .done => true
  | .nested => false

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem all_arcs : Round.program.nodes.all arcsOK = true := by decide +kernel

theorem arc_source {n : Node} (member : n ∈ Round.program.nodes)
    {lib snap env tail out g key} (arc : (g,out) ∈ n.effect.exits)
    (landed : Machine.transfer lib snap env tail out = .ok (pcAt key)) :
    sourceOK n (visit key) = true := by
  have valid := List.all_eq_true.mp (List.all_eq_true.mp all_arcs _ member) (g,out) arc
  match out with
  | .push (.unit ⟨_,[]⟩) => cases landed; exact valid
  | .endGame _ =>
    rw [Machine.transfer] at landed
    obtain ⟨_,_,h⟩ := ok_bind landed
    obtain ⟨seats,_,h⟩ := ok_bind h
    cases seats <;> cases h
  | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => contradiction

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem visits (i : Nat) (hi : i < stageCount) :
    visit (address "七段" i) = .stage i ∧ visit (address "七提交" i) = .commit i := by
  rw [catalogue_checked.2.2.2.2.1] at hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

set_option maxRecDepth 20000 in
theorem last_row :
    atKey Round.program (address "七返回" 5) = [returning 5] ∧
    visit (address "七返回" 5) = .pending 5 ∧ visit (address "七续" 5) = .overflow :=
  ⟨rfl,rfl,rfl⟩

end Rule.Event.Evidence
