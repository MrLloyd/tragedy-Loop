import Protagonist.Propagation

open Joint.Support

#print axioms pump_projection
#print axioms pump_add
#print axioms pump_empty
#print axioms propagate_complete
#print axioms pump_safe
#print axioms propagate_iff
#print axioms pending_models
#print axioms propagate_stable
#print axioms network_scoped
#print axioms inference_stable

namespace QueueCheck

def pair (x y : String) : Relation :=
  ⟨x ++ y, [x,y], [[(x,"0"),(y,"0")],[(x,"1"),(y,"1")]]⟩
def chain := [pair "x" "y", pair "y" "z", Relation.mk "限" ["z"] [[("z","0")]]]
def root : Branch := ⟨[("x","0"),("x","1"),("y","0"),("y","1"),("z","0"),("z","1")],[]⟩
def paused := pump chain root chain 3
def done := resume chain paused 18

#guard (pump chain root chain 0).queue.map Relation.reason == ["xy","yz","限"]
#guard paused.queue.map Relation.reason == ["yz","限"]
#guard paused.branch.domain.length == 5
#guard (resume chain paused 0).queue.map Relation.reason == ["yz","限"]
#guard (resume chain paused 1).queue.map Relation.reason == ["限","xy","yz"]
#guard done.queue.isEmpty
#guard done.branch.domain == [("x","0"),("y","0"),("z","0")]
#guard done.branch.trail.map Change.reason == ["xy","yz","限"]
#guard done.branch.trail.map Change.removed == [[("x","1")],[("y","1")],[("z","1")]]
#guard (propagate chain root).domain == done.branch.domain
#guard (propagate [] root).domain == root.domain
#guard (pump chain done.branch chain 3).queue.isEmpty
#guard (propagate chain done.branch).trail.length == 3

def clearY : Relation := ⟨"空",["y"],[]⟩
def free : Branch := ⟨[("g","停"),("y","0"),("y","1")],[]⟩
def bypass : Relation := ⟨"旁路",["g","y"],[
  [("g","停"),("y","0")],[("g","停"),("y","1")]]⟩
#guard (propagate [clearY] free).domain == [("g","停")]
#guard (propagate [bypass] free).domain == free.domain
-- 只填停用位会误删自由坐标。未知的第二行必须留在上界。
#guard (propagate [{bypass with rows := [[("g","停")]]}] free).domain == [("g","停")]
#guard (propagate [{bypass with rows := bypass.rows.take 1}] free).domain.length == 2

-- 故意漏登 y，排空后再修订仍会变化。补齐登记后 x 与 y 同时清空。
def hidden : Relation := ⟨"漏读",["x"],[[("x","0"),("y","0")]]⟩
def tiny : Branch := ⟨[("x","0"),("y","0")],[]⟩
def stale := propagate [hidden,clearY] tiny
#guard stale.domain == [("x","0")]
#guard (revise stale hidden).domain.isEmpty
#guard (propagate [{hidden with vars := ["x","y"]},clearY] tiny).domain.isEmpty

-- 等与不等无共同行，但各值都有局部支持。
def neq : Relation := ⟨"异",["x","y"],[[("x","1"),("y","0")],[("x","0"),("y","1")]]⟩
#guard (propagate [pair "x" "y",neq] root).domain == root.domain
#guard !(pair "x" "y").rows.any neq.rows.contains

end QueueCheck
