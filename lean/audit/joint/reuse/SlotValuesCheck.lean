import Protagonist.SlotValues

namespace SlotValuesCheck
open Rule Rule.Casting Joint Joint.SlotRelation
open Lean (Json)

def deny : AllowSlot := fun _ _ _ _ _ => false

/-- 期望列直接取输入，避免按求解器排序后再自比。 -/
def inspectRow (j : Json) (good := true) (loads := true) : IO (List (String × Slot)) := do
  let rs ← IO.ofExcept (j.getObjValAs? (List Json) "roster")
  let ns ← IO.ofExcept (rs.mapM (·.getObjValAs? String "name"))
  let expected := ns.filter fun n => !["局外人","模仿犯"].contains n
  let r ← IO.ofExcept (Rule.Casting.decode j)
  let names ← IO.ofExcept (Formal.read r "F1.A")
  let ps ← IO.ofExcept (Formal.values r)
  let loaded := (Formal.load r deny).toOption
  unless (parse j).toOption.isSome == good && loaded.isSome == loads &&
      names == .many .seq cardT (ns.map (V.key "卡")) && ps.map Prod.fst == expected do
    throw (IO.userError s!"名单 {ns} 合法 {(parse j).toOption.isSome} 加载 {loaded.isSome}")
  if good then
    let (g,xs) ← IO.ofExcept (Formal.load r deny)
    let (a,ys) ← IO.ofExcept (Formal.load r allowAll)
    unless !ns.contains "临时工？" && decide ns.Nodup && g.cards == expected &&
        xs == ps.map Prod.snd && !g.permits (g.sorted.map Prod.fst) xs &&
        a.exactTest ys do throw (IO.userError "加载与许可")
  return ps

def run : IO Unit := do
  let js ← IO.ofExcept (Json.parse (← IO.FS.readFile "tests/configs.json") >>= Json.getArr?)
  let ms ← IO.ofExcept (js.mapM (·.getObjValAs? String "m"))
  unless ms == #["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"] do
    throw (IO.userError "缺配置")
  for j in js, m in ms do
    let ps ← inspectRow j
    IO.println s!"{m} 普通 {ps.length}"
    let rs ← IO.ofExcept (j.getObjValAs? (Array Json) "roster")
    let replace := fun i k x => j.setObjVal! "roster" (.arr (rs.set! i (rs[i]!.setObjVal! k x)))
    if m == "FS" then
      discard <| inspectRow (replace 3 "name" (.str "临时工？")) false false
      discard <| inspectRow (replace 3 "name" (.str "男学生")) false
      let out := (rs[3]!.setObjVal! "name" (.str "局外人")).setObjVal! "role"
        (Json.mkObj [("front",.str "杀手"),("back",.null)])
      let copy := (rs[1]!.setObjVal! "name" (.str "模仿犯")).setObjVal! "role" .null
      let temp := rs[1]!.setObjVal! "name" (.str "临时工")
      let extra ← IO.ofExcept (j.getObjVal? "extra")
      let cards := ((rs.set! 1 temp).push out).push copy
      let special := (j.setObjVal! "roster" (.arr cards)).setObjVal! "extra"
        (extra.setObjVal! "copy" (.str "局外人"))
      let qs ← inspectRow special
      unless qs.map Prod.snd == ps.map Prod.snd && qs[1]!.1 == "临时工" do
        throw (IO.userError "例外卡")
    if m == "MC" then
      discard <| inspectRow (replace 2 "sources" (.arr #[])) false
      let qs ← inspectRow (j.setObjVal! "roster" (.arr (rs.swapIfInBounds 2 3)))
      unless qs == (ps.toArray.swapIfInBounds 2 3).toList && ps[2]!.2.sources != ps[3]!.2.sources do
        throw (IO.userError "同面异源交换")
    if m == "AHR" && (ps.filter (·.2.back.isSome)).length != 3 then
      throw (IO.userError "背面")

#eval run
end SlotValuesCheck

#check Joint.SlotValues.excluded
#print axioms Joint.SlotValues.excluded
#check Joint.SlotValues.oneCard
#print axioms Joint.SlotValues.oneCard
#check Joint.SlotValues.sync
#print axioms Joint.SlotValues.sync
#check Joint.SlotValues.decode
#print axioms Joint.SlotValues.decode
#check Joint.SlotValues.checked
#print axioms Joint.SlotValues.checked
#check Joint.SlotValues.values
#print axioms Joint.SlotValues.values
#check Joint.SlotValues.load
#print axioms Joint.SlotValues.load
