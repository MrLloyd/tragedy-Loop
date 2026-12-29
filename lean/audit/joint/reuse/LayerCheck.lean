import Protagonist.ObservationLayer

namespace LayerCheck
open Rule Machine Joint Joint.Support Joint.ObservationRelation Joint.ObservationLayer

def dict := [("甲",["0","1"]),("乙",["0","1"])]
#guard (product dict).length == 4
#guard product [] == [[]]
#guard product [("甲",[])] == []

def verify (b : Block) (expected : List Bool) : IO Unit := do
  let (d,rs) := generate b 2
  let out := (resume rs (pump rs d rs 1) (budget rs d)).branch.domain
  unless out == result b do throw (IO.userError "恢复不同")
  for (yes,i) in expected.zipIdx do
    unless out.contains (tag b i) == yes do throw (IO.userError s!"位置 {i}")
    for e in product b.external do
      unless (row b i e).all out.contains == yes do throw (IO.userError "共享列或旁路")
  let s := RowScan.start d (relation b) []
  unless (s.advance 3).finish.domain == s.finish.domain do throw (IO.userError "行扫描")

def ev (ms : List Message) : Event := ⟨⟨.auto,[]⟩,ms,[],.finish "0" []⟩
def choice (i : String) : Message := ⟨[i],"选择",[i]⟩

-- 构造日志只核验投影，不能提供成功边证据。
def projection (q : Query) (j : Lean.Json) (root : State) : IO Unit := do
  let h : Target := [⟨"0",[("选择",["0"])],[1,0]⟩,⟨"1",[("选择",["1"])],[0,1]⟩,
    ⟨"2",[],[0,0]⟩]
  let a := ev [choice "0"]
  let c := ev [choice "1"]
  let p := fun log => (⟨"U",[0],"样例",[],0,some (j,root,{root with log})⟩ : Path)
  let b : Block := ⟨1,3,{q with target := h},[p [a,c],p [c,a],p [a,c,ev []],
    p [ev [choice "0",choice "1"]]],[]⟩
  verify b [true,false,true,false]
  verify {b with query := {b.query with header := {q.header with days := q.header.days+1}}}
    [false,false,false,false]

def sample (offset : Nat) : IO Unit := do
  let lines := (← IO.FS.readFile "audit/joint/choice-events.jsonl").splitOn "\n"
  let j ← IO.ofExcept ((Lean.Json.parse lines[offset]!).bind (·.getObjVal? "config"))
  let ls ← IO.ofExcept ((Lean.Json.parse lines[offset+1]!).bind (·.getObjValAs? (List Lean.Json) "labels"))
  let root ← IO.ofExcept (Flow.beginGame Round.program Round.extra j)
  let mut t := root
  for l in ls do
    t ← IO.ofExcept (Protocol.takeStep Round.program t l)
    if (visible t "0").any (·.1 == "手牌") then break
  unless (visible t "0").any (·.1 == "手牌") do throw (IO.userError "缺复原")
  let w := " " ++ j.compress ++ " "
  let d := t.log.length
  let z : Path := ⟨"U",[0],w,[],0,none⟩
  let p : Path := ⟨"F",[1],w,t.log.map Event.label,0,none⟩
  let r := {p with source := "A",slot := [0,1],base := d-1}
  let ps := [(z,true),(p,true),(r,true),(z,false)]
  for s in [root,t] do
    for id in ["0","1","2","joint"] do
      let wire ← IO.ofExcept (Protocol.groupedView Round.program s j id (id == "joint") s.log.length)
      let .accepted q ← IO.ofExcept (intake ((wire.setObjVal! "audience" (.str id)).setObjVal!
        "authorized" (.bool (id == "joint")))) | throw (IO.userError "未受理")
      let some b := prepare 2 d q ps [] | throw (IO.userError "建层失败")
      unless (dataAt b 1).isSome && (dataAt b 0).isSome && (dataAt b 3).isNone do
        throw (IO.userError "原串重放")
      let zero := s.log.isEmpty
      verify b [zero,!zero,!zero,true]
      if id == "joint" && !zero then
        projection q j root
        let some old := prepare 1 0 q [(z,true)] [] | throw (IO.userError "零层")
        verify old [false]
        unless tag old 0 != tag b 0 && tag b 1 != tag b 2 &&
            (prepare 1 0 q ps []).isNone && (prepare 2 d q ps (dict ++ dict)).isNone do
          throw (IO.userError "层隔离")
        let some shared := prepare 3 d q [(z,true),(p,true)] dict | throw (IO.userError "共享")
        verify shared [false,true]
        let bad := {q with header := {q.header with days := q.header.days+1}}
        verify {b with query := bad} [false,false,false,true]
  IO.println s!"第 {offset+1} 行，零步与 {d} 步多路径通过"

#eval sample 0
#eval sample 84
#print axioms total_row
#print axioms unique_tag
#print axioms layer_scoped
#print axioms built
#print axioms restored
#print axioms witness
#print axioms paused
#print axioms scan_safe
#print axioms stable_row
#print axioms exact_item
#print axioms original
#print axioms unknown
#print axioms position
#print axioms successful_edge
#print axioms true_pause
end LayerCheck
