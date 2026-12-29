import Protagonist.SlotBridge

namespace SlotBridgeCheck
open Joint Joint.SlotRelation Joint.Support Joint.SlotBridge Rule Rule.Casting
open Lean (Json)

def checkRaw (raw : String) : IO (List Slot) := do
  let j ← IO.ofExcept (Json.parse raw)
  let r ← IO.ofExcept (decode j)
  let r' ← IO.ofExcept (parse j)
  unless r == r' && compatibleRow r do throw (IO.userError "解码")
  let root ← IO.ofExcept (query schema 0 library ⟨r,[],[],[]⟩ "F2.Valid" (.null textT))
  unless root == .null problemT do throw (IO.userError "完整谓词")
  let (g,xs) ← IO.ofExcept (fromRaw raw allowAll)
  let ns := g.names.map (V.key "卡")
  let actual ← IO.ofExcept (Formal.read r "F1.A")
  let .many .set _ uniqueNames ← IO.ofExcept (Unary.apply (.cast .set) actual)
    | throw (IO.userError "名单集合")
  unless actual == .many .seq cardT ns && ns.length == uniqueNames.length do
    throw (IO.userError "名单去重")
  let ps ← IO.ofExcept (Formal.values r)
  let .many .seq t vs ← IO.ofExcept (Formal.read r "F2.槽") | throw (IO.userError "槽")
  let .many .seq u us ← IO.ofExcept (readRows r)
    | throw (IO.userError "左列")
  let eq ← IO.ofExcept (Binary.apply .eq (.pack .bag slotT us) (.pack .bag slotT vs))
  let ys ← IO.ofExcept (us.mapM Make.slot)
  let zs ← IO.ofExcept (vs.mapM Make.slot)
  unless eq == .b true && t == slotT && u == slotT && ys == filled (ps.map Prod.snd) &&
      zs == g.p.slots && decide g.cards.Nodup && ps.map Prod.fst == g.cards &&
      decide (xs.Perm (ps.map Prod.snd)) && filled zs == zs && xs.length == g.cards.length &&
      g.permits (g.sorted.map Prod.fst) xs && g.exactTest xs && g.possible do
    throw (IO.userError "桥接")
  let .fixed _ (some _) := checked raw allowAll | throw (IO.userError "保守门")
  let f : Path := ⟨"F",[0],raw,.fixed g (some xs)⟩
  let u := {f with source := "U", choice := .fixed g (some [])}
  let b : Block := ⟨1,[u,f,u],[]⟩
  let (d,rs) := SlotRelation.generate b 1
  let out := (resume rs (pump rs d rs 1) (budget rs d)).branch.domain
  unless out == result b && [0,1,2].all (fun i => (row b i []).all out.contains) do
    throw (IO.userError "位置恢复")
  return xs

def reject (j : Json) (alloc missing : Bool) : IO Unit := do
  let raw := " " ++ j.compress
  let obj ← IO.ofExcept (Json.parse raw)
  let r ← IO.ofExcept (decode obj)
  let .error _ := parse obj | throw (IO.userError "误受理")
  let .error _ := validate r | throw (IO.userError "制作通过")
  let a ← IO.ofExcept (Formal.read r "F2.获配")
  let m ← IO.ofExcept (Formal.read r "F2.缺来源")
  unless (a == .null problemT) == alloc && (m != .null problemT) == missing do
    throw (IO.userError s!"诊断 {repr a} {repr m}")
  let .unknown := checked raw allowAll | throw (IO.userError "应保留未知")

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
      reject (change j 3 "name" (.str "男学生")) true false
      reject (change j 3 "name" (.str "临时工？")) true false
      reject (change j 3 "sources" (Lean.toJson [("FS.R5",1)])) false false
    if m == "BTX+" then
      unless xs.contains civilian && !(xs.any (·.front == "因果残片")) do throw (IO.userError "覆盖")
    if m == "AHR" then
      unless (xs.filter (·.back.isSome)).length == 3 do throw (IO.userError "成对")
  unless seen == #["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"] do
    throw (IO.userError "缺配置")

#eval run
#print axioms Joint.SlotBridge.allocation_shape
#print axioms Joint.SlotBridge.uniq_sub
#print axioms Joint.SlotBridge.distinct_cards
#print axioms Joint.SlotBridge.restricted
#print axioms Joint.SlotBridge.bindOK
#print axioms Joint.SlotBridge.mapped
#print axioms Joint.SlotBridge.load_data
#print axioms Joint.SlotBridge.compared
#print axioms Joint.SlotBridge.lookup_mem
#print axioms Joint.SlotBridge.reorder
#print axioms Joint.SlotBridge.permits_all
#print axioms Joint.SlotBridge.read_size
#print axioms Joint.SlotBridge.bridge
#print axioms Joint.SlotBridge.support
#print axioms Joint.SlotBridge.unrestricted
#print axioms Rule.Casting.legal_iff
#print axioms Joint.SlotRelation.formal_iff
#print axioms Joint.SlotRelation.bag_iff
#print axioms Joint.SlotRelation.formal_pause
#print axioms Joint.SlotRelation.universal
end SlotBridgeCheck
