import Protagonist.Propagation

open Joint.Support Joint.Support.BuildScan

#print axioms advance_add
#print axioms progress
#print axioms complete
#print axioms invariant
#print axioms saved
#print axioms finish_eq
#print axioms Joint.Support.BuildScan.resume
#print axioms Joint.Support.BuildScan.generate
#print axioms source_eq
#print axioms quota_eq
#print axioms network_resume
#print axioms network_eq
#print axioms network_scoped
#print axioms inference_eq
#print axioms inference_stable
#print axioms restrictSlots_eq

namespace BuildCheck

def g : Gain := ⟨"1","校",["甲","甲"]⟩
def other : Gain := {g with cycle := "2"}
def people := ["乙","甲","甲"]
def s := networkStart people [g,g]
def atStep (n : Nat) := advance n s
def rows (t : State) := t.built.reverse.map Relation.rows
def run (gs : List Gain) :=
  let (b,rs) := network ["乙"] gs
  propagate rs b

#guard (networkStart [] []).todo.isEmpty
#guard (network [] []).1.domain.isEmpty
#guard (network [] [g]).2.map Relation.rows == [[]]
#guard (network people []).1.domain == people.map (master,·)
#guard (network people [g,other]).2.length == 2
#guard (network people [g,other,g]).2.map Relation.vars ==
  [[master,"⑤#0"],[master,"⑤#1"],[master,"⑤#2"],["⑤#0","⑤#2"]]
#guard (plans [] [g,g,g]).length == 6
#guard (quota (g,4) (g,4)).isNone
#guard (quota (g,4) (g,3)).isNone
#guard cost s.todo == 19
#guard cursor (atStep 0) == (0,0,0)
#guard (atStep 1).rejected == [(0,0,"不在同区名单")]
#guard (atStep 1).seen.isEmpty
#guard (atStep 1).todo.head?.map (fun p => p.cells.length) == some 5
#guard (atStep 2).seen == [[(master,"乙"),("⑤#0","流言")]]
#guard cursor (atStep 3) == (0,1,1)
#guard (atStep 6).built.isEmpty
#guard (atStep 6).seen.length == 5
#guard cursor (atStep 7) == (1,0,0)
#guard rows (atStep 7) == [[[(master,"乙"),("⑤#0","流言")],
  [(master,"甲"),("⑤#0","同区")],[(master,"甲"),("⑤#0","流言")],
  [(master,"甲"),("⑤#0","同区")],[(master,"甲"),("⑤#0","流言")]]]
#guard (atStep 14).built.length == 2
#guard (atStep 15).seen == [[("⑤#0","流言"),("⑤#1","同区")]]
#guard (atStep 16).rejected == [(2,1,"同轮双流言"),(1,0,"不在同区名单"),(0,0,"不在同区名单")]
#guard (atStep 18).original.trail.isEmpty
#guard (atStep 18).original.domain == s.original.domain
#guard !(atStep 18).todo.isEmpty
#guard (atStep 19).todo.isEmpty
#guard cursor (atStep 30) == (3,0,0)
#guard rows (advance 3 (advance 9 (atStep 7))) == (networkFormula people [g,g]).2.map Relation.rows
#guard (atStep 19).built.reverse.map Relation.reason ==
  ["轮1 ⑤#0 校的可用来源","轮1 ⑤#1 校的可用来源","轮1 流言四起至多一次"]
#guard (run [g,g]).domain.isEmpty
#guard (run [g,other]).domain.contains (master,"乙")
#guard (run [g,{g with here := ["乙"]}]).domain.contains (master,"乙")
-- 两个局部支持不推出共同赋值，保留原有分歧。
#guard (finish s).2.length == 3
#guard (propagate (network people [g,g]).2 s.original).domain.contains (master,"乙")

end BuildCheck
