import Rules.FriendlyReviewRefusal
namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting Round Deal

namespace Gift
def fieldAt (r : Row) (k : String) := (r.lookup k).getD (.b false)
def dayAt (r : Row) := (fieldAt r "loop").pair (fieldAt r "day")
def stampOf (r : Row) := (fieldAt r "loop").pair ((fieldAt r "day").pair (fieldAt r "phase"))
def treeSlots (r : Row) := if dayAt r ∈ Invariant.items r "friendTree" then 0 else 1
def possibleKeys := (["J","0","1","2"] : List String).flatMap fun name =>
  characterNames.flatMap fun a => [0,1].map fun i => (V.key "席" name).pair (keyAt (.key "卡" a) i)
def available (r : Row) (key : V) := !((Invariant.items r "friendUses").contains ((stampOf r).pair key))
def openSlots (r : Row) := (possibleKeys.filter (available r)).length
end Gift

def giftSlots (s : State) := Gift.treeSlots s.now + Gift.openSlots s.now
noncomputable def giftRank (s : State) : Retry.Budget :=
  if s.now.lookup "phase" = some (.key "文本" "6") then (sample s).rank (giftSlots s)
  else (giftSlots s,0,0)

end Rule.Friendly.Evidence
