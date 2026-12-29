import Protagonist.SlotReads

namespace SlotReadsCheck
open Rule Rule.Casting Joint Joint.SlotRelation
open Lean (Json)

def run : IO Unit := do
  let js ← IO.ofExcept (Json.parse (← IO.FS.readFile "tests/configs.json") >>= Json.getArr?)
  let ms ← IO.ofExcept (js.mapM (·.getObjValAs? String "m"))
  unless ms == #["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"] do
    throw (IO.userError "配置缺失")
  for j in js, m in ms do
    let r ← IO.ofExcept (parse j)
    let sv ← IO.ofExcept (Formal.read r "F2.槽")
    let gv ← IO.ofExcept (Formal.read r "F2.自带身份")
    let .many .seq t vs := sv | throw (IO.userError "槽序列")
    let .many .seq u ys := gv | throw (IO.userError "身份序列")
    let ss ← IO.ofExcept (vs.mapM Make.slot)
    let y ← IO.ofExcept (j.getObjValAs? String "y")
    let x ← IO.ofExcept (j.getObjValAs? (List String) "x")
    let b := match r.lookup "extra.b" with
      | some (.just (.n n)) => some n
      | _ => none
    let added := match r.lookup "extra.added" with
      | some (.just (.key _ n)) => some n
      | _ => none
    let q ← IO.ofExcept (Make.loadSlots m {y,x,b,added})
    let out := (Make.identities m).filter fun n =>
      !(ys.contains (.key "身份" n)) && !(m == "BTX+" && n == "因果残片")
    unless t == slotT && u == roleT && sv.valid && gv.valid && ss == q.slots &&
        q.outsiders == out do throw (IO.userError m)
    if m == "AHR" then
      unless (ss.filter (·.back.isSome)).length == 3 && ss.all (fun s =>
          ys.contains (.key "身份" s.front) &&
          s.back.all (fun n => ys.contains (.key "身份" n))) do
        throw (IO.userError "缺成对面")
    let bad := r.filter (·.1 != "x")
    unless !compatibleRow bad && (Formal.read bad "F2.槽").toOption.isNone &&
        (Formal.read bad "F2.自带身份").toOption.isNone do throw (IO.userError "缺副线")
    let partialRow := Make.fieldRow m q
    unless !compatibleRow partialRow &&
        (Formal.read partialRow "F2.槽").toOption == some sv &&
        (Formal.read partialRow "F2.自带身份").toOption == some gv do
      throw (IO.userError "字段投影")
    IO.println s!"{m} 槽 {vs.length} 自带 {ys.length}"

#eval run
end SlotReadsCheck

#check Joint.SlotReads.granted
#print axioms Joint.SlotReads.granted
#check Joint.SlotReads.readable
#print axioms Joint.SlotReads.readable
#check Joint.SlotReads.total
#print axioms Joint.SlotReads.total
#check Joint.SlotReads.stock
#print axioms Joint.SlotReads.stock
#check Joint.SlotReads.givenRead
#print axioms Joint.SlotReads.givenRead
#check Joint.SlotReads.columns
#print axioms Joint.SlotReads.columns
#check Joint.SlotReads.inventory
#print axioms Joint.SlotReads.inventory
#check Joint.SlotReads.loaded
#print axioms Joint.SlotReads.loaded
#check Joint.SlotReads.load
#print axioms Joint.SlotReads.load
