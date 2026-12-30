import Protagonist.SlotFields

namespace SlotFieldsCheck
open Rule Rule.Casting Joint Joint.SlotRelation
open Lean (Json toJson)

def same : Result V → Result V → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

def compareRows (r t : Row) : IO Unit := do
  for k in ["F2.槽","F2.自带身份"] do
    unless same (Formal.read r k) (Formal.read t k) do throw (IO.userError k)

def verify (label : String) (j : Json) : IO (List Slot) := do
  let r ← IO.ofExcept (parse j)
  let m ← IO.ofExcept (j.getObjValAs? String "m")
  let (g,xs) ← IO.ofExcept (Formal.load r allowAll)
  let t := Make.fieldRow m g.p
  unless compatibleRow r && !compatibleRow t && g.exactTest xs &&
      SlotFields.keys.all (fun k => r.lookup k == t.lookup k) do throw (IO.userError label)
  compareRows r t
  let .many .seq _ vs ← IO.ofExcept (Formal.read r "F2.槽") | throw (IO.userError label)
  let ss ← IO.ofExcept (vs.mapM Make.slot)
  unless ss == g.p.slots do throw (IO.userError label)
  IO.println s!"OK {label} {ss.length}"
  return ss

def role (j : Json) (s : String) := j.setObjVal! "role"
  (Json.mkObj [("front",toJson s),("back",.null)])

def variant (j : Json) (xs : List String) (rs : Array Json) (extra : Json) :=
  ((j.setObjVal! "x" (toJson xs)).setObjVal! "roster" (.arr rs)).setObjVal! "extra" extra

def run : IO Unit := do
  let js ← IO.ofExcept (Json.parse (← IO.FS.readFile "tests/configs.json") >>= Json.getArr?)
  let ms ← IO.ofExcept (js.mapM (·.getObjValAs? String "m"))
  unless ms == #["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"] do
    throw (IO.userError "配置")
  for j in js do
    let m ← IO.ofExcept (j.getObjValAs? String "m")
    let ss ← verify m j
    let rs ← IO.ofExcept (j.getObjValAs? (Array Json) "roster")
    if m == "AHR" then
      unless (ss.filter (·.back.isSome)).length == 3 do throw (IO.userError "成对")
    if m == "FS" then
      let r ← IO.ofExcept (parse j)
      let extra := ("未用",V.n 9)::r ++ [("m",V.b false)]
      compareRows r extra
      let shadow := ("m",V.b false)::r
      unless !compatibleRow shadow && !same (Formal.read shadow "F2.槽") (Formal.read r "F2.槽") do
        throw (IO.userError "首项遮蔽")
      for bad in [r.filter (·.1 != "extra.b"), ("x",V.n 0)::r] do
        unless !compatibleRow bad do throw (IO.userError "坏行")
        compareRows bad (("未用",V.n 0)::bad)
        unless (Formal.read bad "F2.槽").toOption.isNone do throw (IO.userError "故障未触发")
      let more := rs.set! 3 (role rs[3]! "暴徒")
      let fifth := (role rs[2]! "暴徒").setObjVal! "name" (toJson "班长")
      for n in [1,2] do
        let v := variant j ["FS.R5"] (if n == 1 then more else more.push fifth)
          (Json.mkObj [("b",toJson n)])
        let slots' ← verify s!"FS.R5/{n}" v
        unless slots'.length == n+3 do throw (IO.userError "变额")
    if m == "BTX" || m == "BTX+" then
      let v := j.setObjVal! "x" (toJson [m ++ ".R8",m ++ ".R11"])
      let repeated ← verify (m ++ "/双源") v
      unless repeated.any (fun s => s.front == "传谣人" &&
          s.sources == [(m ++ ".R11",1),(m ++ ".R8",1)]) do throw (IO.userError "同面")
    if m == "WM" then
      let card := (role rs[3]! "偏执狂").setObjVal! "name" (toJson "情报商")
      let v := variant j ["WM.R11","WM.R9"] ((rs.set! 3 card).eraseIdx! 4)
        (Json.mkObj [("y2",toJson "WM.R1")])
      discard <| verify "WM/y2" v
    if m == "LL" then
      let v := variant j ["LL.R9","LL.R12"] #[(role rs[0]! "杀手"),rs[1]!,rs[2]!,rs[5]!]
        (Json.mkObj [("added",toJson "杀手")])
      let added ← verify "LL/增添" v
      unless added.any (fun s => s.front == "杀手" && s.sources == [("LL.R9",1)]) do
        throw (IO.userError "追加来源")

#eval run
end SlotFieldsCheck

#check Joint.SlotFields.visible
#print axioms Joint.SlotFields.visible
#check Joint.SlotFields.expression
#print axioms Joint.SlotFields.expression
#check Joint.SlotFields.nested
#print axioms Joint.SlotFields.nested
#check Joint.SlotFields.result
#print axioms Joint.SlotFields.result
#check Joint.SlotFields.bothReads
#print axioms Joint.SlotFields.bothReads
#check Joint.SlotFields.typed
#print axioms Joint.SlotFields.typed
#check Joint.SlotFields.rulesList
#print axioms Joint.SlotFields.rulesList
#check Joint.SlotFields.optNat
#print axioms Joint.SlotFields.optNat
#check Joint.SlotFields.optRole
#print axioms Joint.SlotFields.optRole
#check Joint.SlotFields.projection
#print axioms Joint.SlotFields.projection
#check Joint.SlotFields.arguments
#print axioms Joint.SlotFields.arguments
#check Joint.SlotFields.atCall
#print axioms Joint.SlotFields.atCall
#check Joint.SlotFields.inventory
#print axioms Joint.SlotFields.inventory
#check Joint.SlotFields.decodeList
#print axioms Joint.SlotFields.decodeList
#check Joint.SlotFields.decodeSlot
#print axioms Joint.SlotFields.decodeSlot
#check Joint.SlotFields.loadSlots_of_reads
#print axioms Joint.SlotFields.loadSlots_of_reads
#check Joint.SlotFields.fetchAll
#print axioms Joint.SlotFields.fetchAll
#check Joint.SlotFields.cardKeys
#print axioms Joint.SlotFields.cardKeys
#check Joint.SlotFields.load
#print axioms Joint.SlotFields.load
