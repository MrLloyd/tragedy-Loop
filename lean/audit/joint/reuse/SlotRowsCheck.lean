import Protagonist.SlotRows

namespace SlotRowsCheck
open Rule Rule.Casting Joint Joint.SlotRelation Joint.SlotValid Joint.SlotBridge
open Lean (Json)

def verify (j : Json) : IO Unit := do
  let r ← IO.ofExcept (parse j)
  let (g,xs) ← IO.ofExcept (Formal.load r allowAll)
  let ps ← IO.ofExcept (Formal.values r)
  let a ← IO.ofExcept (eval (castDef :: deps) (view r) unitRow allocationRows)
  let b ← IO.ofExcept (eval deps (view r) unitRow slots)
  let .many .seq t us ← IO.ofExcept (readRows r) | throw (IO.userError "左列")
  let .many .seq u vs ← IO.ofExcept (Formal.read r "F2.槽") | throw (IO.userError "右列")
  let cmp ← IO.ofExcept (Binary.apply .eq (.pack .bag slotT us) (.pack .bag slotT vs))
  let left ← IO.ofExcept (us.mapM Make.slot)
  let right ← IO.ofExcept (vs.mapM Make.slot)
  unless a == .many .seq slotT us && b == .many .seq slotT vs &&
      t == slotT && u == slotT && a.valid && b.valid && cmp == .b true &&
      left == filled (ps.map Prod.snd) && right == g.p.slots && g.exactTest xs do
    throw (IO.userError "整槽或名单顺序不符")
  IO.println s!"{← IO.ofExcept (j.getObjValAs? String "m")} {ps.length}/{us.length}"

def run : IO Unit := do
  let js ← IO.ofExcept (Json.parse (← IO.FS.readFile "tests/configs.json") >>= Json.getArr?)
  let ms ← IO.ofExcept (js.mapM (·.getObjValAs? String "m"))
  unless ms == #["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"] do
    throw (IO.userError "配置清单")
  for j in js do verify j
  -- 与合法制作分开检查解码器，原始来源列不允许去重或重排。
  let src := fun k => V.pair (.key "规则" k) (.n 1)
  let v := V.pair (.pair (.key "身份" "平民") (.just (.key "身份" "杀人狂")))
    (.many .bag sourceT [src "B",src "A",src "B"])
  let s ← IO.ofExcept (Make.slot v)
  unless s.sources == [("B",1),("A",1),("B",1)] && filled [civilian,s,s] == [s,s] do
    throw (IO.userError "来源顺序或重数")

#eval run
end SlotRowsCheck
#check Joint.SlotRows.same
#print axioms Joint.SlotRows.same
#check Joint.SlotRows.left
#print axioms Joint.SlotRows.left
#check Joint.SlotRows.extraCheck
#print axioms Joint.SlotRows.extraCheck
#check Joint.SlotRows.right
#print axioms Joint.SlotRows.right
#check Joint.SlotRows.appendStep
#print axioms Joint.SlotRows.appendStep
#check Joint.SlotRows.sequence
#print axioms Joint.SlotRows.sequence
#check Joint.SlotRows.shape
#print axioms Joint.SlotRows.shape
#check Joint.SlotRows.transfer
#print axioms Joint.SlotRows.transfer
#check Joint.SlotRows.raw
#print axioms Joint.SlotRows.raw
#check Joint.SlotRows.columns
#print axioms Joint.SlotRows.columns
#check Joint.SlotRows.scope
#print axioms Joint.SlotRows.scope
#check Joint.SlotRows.independent
#print axioms Joint.SlotRows.independent
#check Joint.SlotRows.item
#print axioms Joint.SlotRows.item
#check Joint.SlotRows.push
#print axioms Joint.SlotRows.push
#check Joint.SlotRows.together
#print axioms Joint.SlotRows.together
#check Joint.SlotRows.ordered
#print axioms Joint.SlotRows.ordered
#check Joint.SlotRows.emptySlot
#print axioms Joint.SlotRows.emptySlot
#check Joint.SlotRows.decoded
#print axioms Joint.SlotRows.decoded
#check Joint.SlotRows.evidence
#print axioms Joint.SlotRows.evidence
#check Joint.SlotRows.loaded
#print axioms Joint.SlotRows.loaded
#check Joint.SlotRows.acceptedRaw
#print axioms Joint.SlotRows.acceptedRaw
