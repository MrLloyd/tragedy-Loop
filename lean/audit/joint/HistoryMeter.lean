import Protagonist.Boundary
import Protagonist.Schedule

/-! 固定正向样本。只由既有制作和标签产生观察，计数不进入求解协议。 -/
open Joint Rule Machine Lean

private def requireCase (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def sample (name : String) : IO (Json × List Json) := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile ("audit/joint/fixtures/" ++ name ++ ".json")))
  return (← IO.ofExcept (j.getObjVal? "config"),← IO.ofExcept (j.getObjValAs? (List Json) "labels"))

private def query (j : Json) (s : State) : IO Query := do
  let v ← IO.ofExcept (Rule.Protocol.groupedView Round.program s j "joint" true s.log.length)
  let .accepted q ← IO.ofExcept (intake ((v.setObjVal! "audience" (.str "joint")).setObjVal!
    "authorized" (.bool true))) | throw (IO.userError "未受理")
  return q

private def path (j : Json) (labels : List Json) (marks : List (Nat × String)) : IO State := do
  let mut s ← IO.ofExcept (Flow.beginGame Round.program Round.extra j)
  for label in labels do
    s ← IO.ofExcept (Rule.Protocol.takeStep Round.program s label)
    if let some tag := marks.lookup s.log.length then
      let q ← query j s
      let b := q.delivery
      requireCase (b.tag == tag && exactView q.target s) s!"{s.log.length} 期望{tag}，得到{repr b}"
      IO.println s!"{s.log.length} {tag}"
  return s

private def boundary : IO Unit := do
  let (c,ls) ← sample "same"
  let _ ← path c (ls.take 67) [(4,"复原发牌"),(9,"进入①"),(12,"①结束"),(13,"②整批结束"),
    (14,"③放置"),(16,"③放置"),(28,"④结束"),(38,"⑤结束"),(43,"⑥结束"),
    (44,"⑦判定发生"),(46,"⑦效果反馈"),(59,"⑦效果收束"),(60,"⑧交替"),(67,"⑨结束")]
  let (j,cs) ← sample "cross"
  let s ← path j (cs.take 76) [(72,"⑨结束"),(76,"轮回结算")]
  let vote := Rule.Protocol.Wire.pick ["0","1","2"] (.vote true)
  let t ← IO.ofExcept (Rule.Protocol.takeStep Round.program s (toJson vote))
  requireCase ((← query j t).delivery.tag == "决战准备") "商议尾项掩盖决战入口"
  let test := fun (phase : String) (msgs : List Msg) =>
    msgs.foldl Delivery.read {phase}
  let panel := fun (k : String) => ("盘面",["阶段","=",k,";"])
  requireCase ((test "7" [panel "8"]).logOnly &&
    (test "7" [("事件",["失踪","未发生"]),panel "8"]).logOnly &&
    !(test "7" [("事件",["失踪","发生"]),panel "8"]).logOnly) "空日或未发生多查效果"
  requireCase ((test "6" [("拒绝",["医生"])]).tag == "⑥拒绝反馈" &&
    (test "4" [("盘面",["角色","大小姐","=","医院","活",";"])]).tag == "④实移反馈" &&
    (test "6" [("盘面",["实物","护士","不安","=","0",";"])]).tag == "⑥结算反馈" &&
    (test "6" [panel "轮末"]).tag == "中断或轮末" &&
    (test "6" [("终局",["0","1","2"]),panel "终局"]).tag == "终局" &&
    (test "轮末" [panel "C推理"]).tag == "C推理") "结算反馈或实际出口"
  IO.println "一致放弃进入决战，局部交付的冻结、拒绝、⑥、空日、未发生、终局与 LL 入口通过"

/-- 只审计这个两步样本。由未改动的首命中计数定位实际访问的行，
    逐行区分已访问的冲突、未访问的兄弟及其下方省去的边。 -/
private def firstCuts (h : Target) (s : State) : IO (Nat × Nat × Nat) := do
  let r := search {} h s 2
  let some n ← IO.ofExcept (normalize Round.program s) | throw (IO.userError "缺声明域")
  let mut remaining := r.counts.steps
  let mut conflicts := 0
  let mut avoided := 0
  for l in nextRows {} h s n do
    if remaining == 0 then break
    let t ← IO.ofExcept (execute Round.program s n l)
    let part := search {} h t 1
    requireCase (!part.failed && remaining ≥ 1 + part.counts.steps) "首命中行数"
    remaining := remaining - 1 - part.counts.steps
    let some m ← IO.ofExcept (normalize Round.program t) | throw (IO.userError "缺参数域")
    let rows := nextRows {} h t m
    if !fits h t then
      requireCase (part.counts.steps == 0) "矛盾后仍展开"
      conflicts := conflicts + 1
      avoided := avoided + rows.length
    for k in rows.take part.counts.steps do
      let u ← IO.ofExcept (execute Round.program t m k)
      if !fits h u then conflicts := conflicts + 1
    if part.hit.isSome then requireCase (remaining == 0) "首命中未短路"
  requireCase (!r.failed && remaining == 0) "实际展开数不符"
  return (r.counts.steps,conflicts,avoided)

private def countHistory : IO Unit := do
  let (c,ls) ← sample "same"
  let (j,spent) ← sample "spent"
  let a ← path c (ls.take 90) []
  let b ← path j spent []
  let z ← (ls.drop 90).foldlM (fun t l => IO.ofExcept (Rule.Protocol.takeStep Round.program t l)) a
  let q ← query c z
  let t ← IO.monoNanosNow
  let mut total : Forest := {}
  let mut possible := 0
  for s in [a,b] do
    let f := forest true q.target s 2
    total := total.join f
    let rows ← IO.ofExcept (enabled Round.program s)
    possible := possible + rows.length
    for l in rows do
      let next ← IO.ofExcept (step Round.program s l)
      possible := possible + (← IO.ofExcept (enabled Round.program next)).length
  requireCase (!total.failed && total.states == [z]) "两根联合反查"
  let elapsed := (← IO.monoNanosNow)-t
  let (x,c₁,a₁) ← firstCuts q.target a
  let (y,c₂,a₂) ← firstCuts q.target b
  requireCase (x + y == 13) "与原始计数不符"
  IO.println (Json.mkObj [("原始边上界",toJson possible),("展开",toJson total.steps),
    ("复核首命中冲突",toJson (c₁+c₂)),("复核首命中因冲突避免",toJson (a₁+a₂)),
    ("前缀冲突",toJson total.cuts),("避免展开",toJson (possible-total.steps)),
    ("相容历史",toJson total.states.length),("含独立计数纳秒",toJson elapsed)]).compress

def main (args : List String) : IO Unit := do
  if args == ["meter"] then countHistory else boundary
