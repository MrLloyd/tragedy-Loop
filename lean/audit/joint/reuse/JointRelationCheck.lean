import Protagonist.JointRelation

namespace JointRelationCheck
open Rule Machine Joint Joint.Support Joint.JointRelation

def dict := [("P",["0","1"]),("C",["同"])]
def verify (t : Tables) (expected : List Bool) : IO Unit := do
  let out := t.out
  let n := budget t.rs t.seed
  let size := (ObservationLayer.plan t.obs).cells.length
  for cut in (if expected.length > 2 then [size+1] else [1,size,size+1]) do
    let resumed := restart t cut 1 (n-1)
    unless resumed.queue.isEmpty && resumed.branch.domain == out do throw (IO.userError "断点")
  for r in t.rs do
    let scan := RowScan.start t.seed r []
    unless (scan.advance 5).finish.domain == scan.finish.domain do throw (IO.userError "行扫描")
  for (yes,i) in expected.zipIdx do
    unless out.contains (ObservationLayer.tag t.obs i) == yes do throw (IO.userError s!"位置 {i}")
    for e in ObservationLayer.product t.obs.external do
      let v := joined t i e
      unless decide (v.map Prod.fst).Nodup && v.all out.contains == yes do throw (IO.userError "联合行")

-- 仅在隔离反例中注入库存过量的图，正式 checked 不产生这种拒绝。
def conflict (b : ObservationLayer.Block) : IO Unit := do
  let g : SlotRelation.Input := ⟨⟨[],Family.ofList [none],Family.ofList [none]⟩,
    {y := "甲",x := [],slots := [⟨"乙",none,[]⟩]},allowAll⟩
  let t : Tables := ⟨b,fun p => if p.labels.isEmpty then .unknown else .fixed g (some [])⟩
  unless (ObservationLayer.result b).contains (ObservationLayer.tag b 1) &&
      (SlotRelation.result t.slots).contains (SlotRelation.tag t.slots 0) &&
      !(ObservationLayer.accepted b 0) && !(SlotRelation.accepted t.slots 1) do
    throw (IO.userError "错位前提")
  verify t [false,false]

def sample (offset : Nat) (id : String) : IO Unit := do
  let lines := (← IO.FS.readFile "audit/joint/choice-events.jsonl").splitOn "\n"
  let j ← IO.ofExcept ((Lean.Json.parse lines[offset]!).bind (·.getObjVal? "config"))
  let ls ← IO.ofExcept ((Lean.Json.parse lines[offset+1]!).bind (·.getObjValAs? (List Lean.Json) "labels"))
  let root ← IO.ofExcept (Flow.beginGame Round.program Round.extra j)
  let mut s := root
  let mut t := root
  for l in ls do
    s := t
    t ← IO.ofExcept (Protocol.takeStep Round.program t l)
    if (visible s "0").any (·.1 == "手牌") && visible s "0" == visible t "0" &&
        visible s "1" == visible t "1" && visible s "2" == visible t "2" then break
  let wire ← IO.ofExcept (Protocol.groupedView Round.program s j id (id == "joint") s.log.length)
  let .accepted q ← IO.ofExcept (intake ((wire.setObjVal! "audience" (.str id)).setObjVal!
    "authorized" (.bool (id == "joint")))) | throw (IO.userError "未受理")
  unless exactView q.target t && s.log.length + 1 == t.log.length do throw (IO.userError "无静默边")
  let w := " " ++ j.compress ++ " "
  let d := t.log.length
  let z : ObservationLayer.Path := ⟨"F",[0],w,[],0,some (j,root,s)⟩
  let p := {z with labels := s.log.map Event.label}
  let r := {p with labels := t.log.map Event.label}
  let some a := prepare "F" 1 d q [(z,true),(p,true)] dict | throw (IO.userError "建层")
  verify a [false,true]
  conflict a.obs
  let some b := prepare "F" 2 d q [(r,true),(p,true),(p,true),(z,true),(z,false),
    ({z with raw := "?"},true)] [] | throw (IO.userError "重排")
  verify b [true,true,true,false,true,true]
  unless (ObservationLayer.dataAt b.obs 0).isSome && (ObservationLayer.dataAt b.obs 1).isSome &&
      (ObservationLayer.dataAt b.obs 4).isNone &&
      (SlotRelation.atPath b.slots 1).gate == "定" &&
      (SlotRelation.atPath b.slots 4).gate == "★" &&
      (SlotRelation.atPath b.slots 5).gate == "★" do throw (IO.userError "证据边界")
  let old := {r with source := "A", base := d-1}
  let some c := prepare "A" 3 1 q [(old,true)] [] | throw (IO.userError "续史")
  verify c [true]
  unless (prepare "A" 4 0 q [(old,true)] []).isNone &&
      (prepare "A" 4 1 q [({old with base := d+1},true)] []).isNone &&
      (prepare "F" 4 d q [(old,true)] []).isNone &&
      (prepare "F" 4 d q [({p with base := 1},true)] []).isNone &&
      (prepare "F" 4 d q [(p,true)] (dict ++ dict)).isNone &&
      (prepare "F" 4 d q [(p,true)] [("空",[])]).isNone do throw (IO.userError "坏层")
  let some u := prepare "U" 5 d q [({p with source := "U"},true),({z with source := "U"},true)] []
    | throw (IO.userError "通用")
  verify u [true,false]
  unless (SlotRelation.atPath u.slots 0).gate == "★" do throw (IO.userError "U 未旁路")
  IO.println s!"行 {offset+1}，{id}，同观长度 {d-1} 和 {d} 通过"

#eval sample 0 "0"
#eval sample 84 "joint"
#check Joint.JointRelation.aligned_indices
#print axioms Joint.JointRelation.aligned_indices
#check Joint.JointRelation.separate
#print axioms Joint.JointRelation.separate
#check Joint.JointRelation.outsideO
#print axioms Joint.JointRelation.outsideO
#check Joint.JointRelation.outsideC
#print axioms Joint.JointRelation.outsideC
#check Joint.JointRelation.witness
#print axioms Joint.JointRelation.witness
#check Joint.JointRelation.projection
#print axioms Joint.JointRelation.projection
#check Joint.JointRelation.stable_row
#print axioms Joint.JointRelation.stable_row
#check Joint.JointRelation.restored
#print axioms Joint.JointRelation.restored
#check Joint.JointRelation.complete
#print axioms Joint.JointRelation.complete
#check Joint.JointRelation.paused
#print axioms Joint.JointRelation.paused
#check Joint.JointRelation.scan
#print axioms Joint.JointRelation.scan
#check Joint.JointRelation.prepared
#print axioms Joint.JointRelation.prepared
#check Joint.JointRelation.position
#print axioms Joint.JointRelation.position
#check Joint.JointRelation.kept
#print axioms Joint.JointRelation.kept
#check Joint.JointRelation.index
#print axioms Joint.JointRelation.index
#check Joint.JointRelation.unknown
#print axioms Joint.JointRelation.unknown
#check Joint.JointRelation.universal
#print axioms Joint.JointRelation.universal
#check Joint.JointRelation.fixed
#print axioms Joint.JointRelation.fixed
#check Joint.JointRelation.exact_item
#print axioms Joint.JointRelation.exact_item
#check Joint.JointRelation.true_pause
#print axioms Joint.JointRelation.true_pause
#check Joint.JointRelation.split_run
#print axioms Joint.JointRelation.split_run
#check Joint.JointRelation.reverse
#print axioms Joint.JointRelation.reverse
#check Joint.JointRelation.total
#print axioms Joint.JointRelation.total
#check Joint.JointRelation.edge
#print axioms Joint.JointRelation.edge
#check Joint.JointRelation.checked_fixed
#print axioms Joint.JointRelation.checked_fixed
end JointRelationCheck
