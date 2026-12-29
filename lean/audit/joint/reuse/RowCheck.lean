import Protagonist.Propagation

open Joint.Support

#print axioms RowScan.advance_add
#print axioms RowScan.frozen
#print axioms RowScan.progress
#print axioms RowScan.start_limit
#print axioms RowScan.complete
#print axioms RowScan.advance_decode
#print axioms RowScan.scan_eq
#print axioms RowScan.uncommitted
#print axioms RowScan.finish_resume
#print axioms RowScan.finish_eq
#print axioms RowScan.to_revise
#print axioms pump_rows

namespace RowCheck

def x : Atom := ("x","0")
def y : Atom := ("y","0")
def z : Atom := ("x","1")
def r : Relation := ⟨"修订",["x"],[[x,("缺","值")],[x]]⟩
def b : Branch := ⟨[x,z,y,x,z],[⟨"旧",[y]⟩]⟩
def s := RowScan.start b r [r,r]
def p := s.advance 1
#guard s.left == 15
#guard (s.advance 0).rows == r.rows
#guard p.rows == [[x]]
#guard p.todo == b.domain
#guard p.commit.domain == b.domain
#guard p.tail.map Relation.reason == ["修订","修订"]
#guard (p.advance 1).kept == [x]
#guard (p.advance 1).todo == [z,y,x,z]
#guard (p.advance 4).dropped == [z]
#guard (p.advance 4).commit.trail.map Change.reason == ["旧"]
#guard (p.advance 4).commit.domain == b.domain
#guard (p.advance 5).kept == [y,x]
#guard p.finish.domain == [x,y,x]
#guard p.finish.trail.map Change.removed == [[z,z],[y]]
#guard (s.advance 11).todo.isEmpty
#guard (pump [r] b [r] 1).queue.map Relation.reason == ["修订"]
#guard (pump [r] b [r] 2).queue.isEmpty

def short := RowScan.start b {r with rows := [[x],[],[x]]} []
#guard (short.advance 1).todo == [z,y,x,z]
#guard (short.advance 1).rows == short.table.rows
#guard (short.advance 1).kept == [x]
#guard (revise b {r with rows := []}).domain == [y]
#guard (revise b {r with rows := [[]]}).domain == [y]
#guard (revise b {r with vars := []}).domain == b.domain
#guard (RowScan.start ⟨[],[]⟩ r []).left == 0
#guard (revise ⟨[],[]⟩ r).trail.isEmpty

-- 不登记 y 也不能忽略行内对 y 的读取。
def hidden : Relation := ⟨"漏登",["x"],[[x,y]]⟩
#guard (revise ⟨[x],[]⟩ hidden).domain.isEmpty
def bypass : Relation := ⟨"旁路",["x","y"],[[x,y],[z,y]]⟩
#guard ((RowScan.start b bypass []).advance 1).finish.domain == b.domain
#guard (revise b {bypass with rows := [[x,y]]}).domain == [x,y,x]
#guard (revise b {bypass with rows := []}).trail.map Change.removed == [b.domain,[y]]

end RowCheck
