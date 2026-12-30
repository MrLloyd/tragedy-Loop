import Protagonist.SlotValid

namespace SlotValidCheck
open Joint Joint.SlotRelation Joint.SlotValid Rule Rule.Casting
open Lean (Json)

/-- 在无效制作上也单查三个诊断，区分早停与后续校验。 -/
def probe (j : Json) (good role alloc missing unique : Bool) : IO Row := do
  let r ← IO.ofExcept (decode j)
  let rootValue ← IO.ofExcept (query schema 0 library ⟨r,[],[],[]⟩ "F2.Valid" (.null textT))
  let c ← IO.ofExcept (Formal.read r "F2.角色")
  let a ← IO.ofExcept (Formal.read r "F2.获配")
  let m ← IO.ofExcept (Formal.read r "F2.缺来源")
  let ns ← IO.ofExcept (Formal.read r "F1.A")
  let cards ← IO.ofExcept (j.getObjValAs? (Array Json) "roster")
  let keys ← IO.ofExcept (cards.toList.mapM fun x => x.getObjValAs? String "name")
  let d ← IO.ofExcept (eval deps (view r) unitRow (distinctSeq names))
  let first := if missing then m else if !alloc then a else c
  unless compatibleRow r && (parse j).toOption.isSome == good &&
      rootValue == first && (rootValue == .null problemT) == good &&
      (c == .null problemT) == role && (a == .null problemT) == alloc &&
      (m != .null problemT) == missing && ns == .many .seq cardT (keys.map (V.key "卡")) &&
      d == .b unique do
    throw (IO.userError s!"读点 {keys} {repr rootValue} {repr c} {repr a} {repr m} {repr d}")
  return r

def checkRaw (raw : String) : IO (List Slot) := do
  let j ← IO.ofExcept (Json.parse raw)
  let r ← probe j true true true false true
  let (g,xs) ← IO.ofExcept (Formal.load r allowAll)
  let ns ← IO.ofExcept (Formal.read r "F1.A")
  let z ← IO.ofExcept (eval deps (view r) unitRow slots)
  let d ← IO.ofExcept (eval deps (view r) (("槽表",z)::unitRow) (distinctSeq names))
  let left ← IO.ofExcept (eval (castDef :: deps) (view r) unitRow SlotBridge.allocationRows)
  let other ← IO.ofExcept (SlotBridge.readRows r)
  let stock ← IO.ofExcept (Formal.read r "F2.槽")
  unless ns == .many .seq cardT (g.names.map (V.key "卡")) && decide g.cards.Nodup &&
      d == .b true && left == other && z == stock do throw (IO.userError "名单或槽调用")
  return xs

def reject (j : Json) (alloc missing : Bool) (role := true) (unique := true) : IO Unit := do
  discard <| probe j false role alloc missing unique

-- 复用 SlotBridgeCheck 的输入变体，独立检查上述读点。
def run : IO Unit := do
  let js ← IO.ofExcept (Json.parse (← IO.FS.readFile "tests/configs.json") >>= Json.getArr?)
  let mut seen := #[]
  for j in js do
    let m ← IO.ofExcept (j.getObjValAs? String "m")
    seen := seen.push m
    let xs ← checkRaw (" " ++ j.compress ++ "\n")
    IO.println s!"{m} {xs.length}/{(filled xs).length}"
    let rs ← IO.ofExcept (j.getObjValAs? (Array Json) "roster")
    let change := fun (obj : Json) (i : Nat) (key : String) (val : Json) =>
      obj.setObjVal! "roster" (.arr (rs.set! i (rs[i]!.setObjVal! key val)))
    if m == "BTX" then
      let base := j.setObjVal! "x" (Lean.toJson ["BTX.R8","BTX.R11"])
      let a := Lean.toJson ("BTX.R8",1)
      let b := Lean.toJson ("BTX.R11",1)
      let write := fun ss => change base 1 "sources" (.arr ss)
      let auto ← checkRaw base.compress
      let ab ← checkRaw (write #[a,b]).compress
      let ba ← checkRaw (write #[b,a]).compress
      unless auto == ab && ab == ba && ab[1]!.sources == [("BTX.R11",1),("BTX.R8",1)] do
        throw (IO.userError s!"截顶 {repr ab}")
      reject (write #[a,a]) false false
      reject (write #[a,b,b]) false false
    if m == "MC" then
      let src ← IO.ofExcept (rs[3]!.getObjVal? "sources")
      reject (change j 2 "sources" (.arr #[])) true true
      reject (change j 2 "sources" src) false false
      let swapped ← checkRaw (j.setObjVal! "roster" (.arr (rs.swapIfInBounds 2 3))).compress
      unless swapped == (xs.toArray.swapIfInBounds 2 3).toList do throw (IO.userError "同面异源")
    if m == "FS" then
      let out := ((rs[3]!.setObjVal! "name" (.str "局外人")).setObjVal! "role"
        (Lean.Json.mkObj [("front",.str "杀手"),("back",.null)]))
      let copy := (rs[1]!.setObjVal! "name" (.str "模仿犯")).setObjVal! "role" .null
      let temp := rs[1]!.setObjVal! "name" (.str "临时工")
      let extra ← IO.ofExcept (j.getObjVal? "extra")
      let special := (j.setObjVal! "roster" (.arr (((rs.set! 1 temp).push out).push copy))).setObjVal!
        "extra" (extra.setObjVal! "copy" (.str "局外人"))
      let sx ← checkRaw special.compress
      unless sx == xs do throw (IO.userError "特殊卡")
      reject (change j 3 "name" (.str "男学生")) true false false false
      reject (change j 3 "name" (.str "临时工？")) true false false true
      reject (change j 3 "sources" (Lean.toJson [("FS.R5",1)])) false false
    if m == "BTX+" then
      unless xs.contains civilian && !(xs.any (·.front == "因果残片")) do throw (IO.userError "覆盖")
    if m == "AHR" then
      unless (xs.filter (·.back.isSome)).length == 3 do throw (IO.userError "成对")
  unless seen == #["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"] do
    throw (IO.userError "缺配置")

#eval run

#check Joint.SlotValid.root
#print axioms Joint.SlotValid.root
#check Joint.SlotValid.binding
#print axioms Joint.SlotValid.binding
#check Joint.SlotValid.branch
#print axioms Joint.SlotValid.branch
#check Joint.SlotValid.step
#print axioms Joint.SlotValid.step
#check Joint.SlotValid.skipChecks
#print axioms Joint.SlotValid.skipChecks
#check Joint.SlotValid.call
#print axioms Joint.SlotValid.call
#check Joint.SlotValid.passed
#print axioms Joint.SlotValid.passed
#check Joint.SlotValid.checks
#print axioms Joint.SlotValid.checks
#check Joint.SlotValid.reads
#print axioms Joint.SlotValid.reads
#check Joint.SlotValid.firstTest
#print axioms Joint.SlotValid.firstTest
#check Joint.SlotValid.distinctTest
#print axioms Joint.SlotValid.distinctTest
#check Joint.SlotValid.nameEval
#print axioms Joint.SlotValid.nameEval
#check Joint.SlotValid.compareNames
#print axioms Joint.SlotValid.compareNames
#check Joint.SlotValid.found
#print axioms Joint.SlotValid.found
#check Joint.SlotValid.rosterType
#print axioms Joint.SlotValid.rosterType
#check Joint.SlotValid.nameFold
#print axioms Joint.SlotValid.nameFold
#check Joint.SlotValid.nameKeys
#print axioms Joint.SlotValid.nameKeys
#check Joint.SlotValid.cardRead
#print axioms Joint.SlotValid.cardRead
#check Joint.SlotValid.loadNames
#print axioms Joint.SlotValid.loadNames
#check Joint.SlotValid.distinct
#print axioms Joint.SlotValid.distinct
#check Joint.SlotValid.masks
#print axioms Joint.SlotValid.masks
#check Joint.SlotValid.allocation
#print axioms Joint.SlotValid.allocation
#check Joint.SlotValid.parsed
#print axioms Joint.SlotValid.parsed
end SlotValidCheck
