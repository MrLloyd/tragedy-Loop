import Rules.FinaleCost

open Rule Lean Rule.Machine Rule.Space.Cost
#print axioms Rule.Finale.round_previous
#print axioms Rule.Finale.all_destinations
#print axioms Rule.Finale.round_descent
#print axioms Rule.Finale.reachable_descent

namespace FinaleRoundTest
def heroes := ["0","1","2"]
def initialLeader : Label := ⟨.pick heroes,[.key "席" "0"]⟩
def giveUp : Label := ⟨.pick heroes,[.b true]⟩
def letter (tag : String) : Label := ⟨.draw,[.key "文本" tag]⟩
def answer (a r : String) : Label :=
  ⟨.pick heroes,[.pair (.pair (.key "卡" a) (.key "文本" "单")) (.key "身份" r)]⟩
def check (ok : Bool) (name : String) : IO Unit := unless ok do throw (IO.userError name)
def start (c : Json) := IO.ofExcept (Flow.beginGame Round.program Round.extra c)
def take (s : State) (l : Label) : IO State := IO.ofExcept (step Round.program s l)

def draw (c : Json) : IO Unit := do
  let s ← start c
  let u ← take (← take s initialLeader) automatic
  let labels ← IO.ofExcept (enabled Round.program u)
  let choices := ["ABC","ACB","BAC","BCA","CAB","CBA"].map letter
  check (labels == choices) "真实开局抽取域"
  for label in labels do
    let [.key _ order] := label.values | throw (IO.userError "抽取形状")
    let values := order.toList.map String.singleton
    let v ← take u label
    let some ev := v.log.getLast? | throw (IO.userError "缺抽取日志")
    check (ev.next == pcAt "商议" &&
      v.now.lookup "letters" == some (.many .seq textT (values.map (V.key "文本")))) "抽取未写或续点错误"
    for (seat,name) in heroes.zip values do
      check (project seat ev.messages == [("字母",[name])] && observe v seat 2 == observe u seat 2)
        "字母接收者或历史截回"
    check (project "J" ev.messages == [] && observe v "J" 3 == observe u "J" 2) "剧作家获知分配"
    let .ok r := expand Round.program s [initialLeader,label] | throw (IO.userError "LL 补步错误")
    check (r.labels.take 3 == [initialLeader,automatic,label] &&
      r.state.log.take 3 == v.log && explicitInputs r.labels == [initialLeader,label]) "LL 补步与前缀不合"
  let .error _ := step Round.program u (letter "AAB") | throw (IO.userError "非法双射通过")
  IO.println "完整装配 LL 六抽取、四席消息、截回、补步和重复字母拒绝通过。"

def ordinary (c : Json) : IO Unit := do
  let s ← start c
  let mut t ← IO.ofExcept (replay Round.program s [initialLeader,automatic,giveUp,automatic])
  let all ← IO.ofExcept (enabled Round.program t)
  let correct := [answer "医生" "亲友",answer "职员" "主谋",answer "男学生" "传谣人",answer "女学生" "平民"]
  check (t.pc == pcAt "答题" && all.length == 36 && all.eraseDups.length == 36) "首答数量"
  for l in all do
    let judged ← take t l
    check (judged.pc == pcAt "判定") "缺判定"
    let u ← take judged automatic
    let ok := correct.contains l
    check (outcome u == (if ok then none else some ["J"])) "首答正误"
    let some last := u.log.getLast? | throw (IO.userError "缺判定日志")
    let expected := if ok then [("判定",["正确"])] else
      [("判定",["错误"]),("终局",["J"]),("盘面",["阶段","=","终局",";"])]
    for seat in "J"::heroes do
      check (project seat last.messages == expected) s!"首答可见信息 {reprStr (project seat last.messages)}"
  for (l,i) in correct.zipIdx do
    let labels ← IO.ofExcept (enabled Round.program t)
    check (labels.length == 36-9*i) "余题未降"
    t ← take (← take t l) automatic
  check (outcome t == some heroes) "答完无胜者"
  let .ok r := expand Round.program s ([initialLeader,giveUp] ++ correct)
    | throw (IO.userError "FS 补步错误")
  check (r.state == t && r.labels.length == 12) "FS 补步与显式日志不合"
  IO.println "完整装配 FS 商议放弃、36 首答的全部后继及四席判定、逐步答完和补步通过。"

def run : IO Unit := do
  let t ← IO.ofExcept (certify Round.program)
  let keys := (Round.program.nodes.map Node.key).eraseDups
  check (bounds Round.program t && covers Round.program t && keys.length == t.length)
    "编译证书未覆盖全部地址"
  IO.println s!"程序节点 {Round.program.nodes.length}，地址 {t.length}，最大自动段代价 {(t.map Prod.snd).max?}。"
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "缺制作")
  for c in rows do
    let m ← IO.ofExcept (c.getObjValAs? String "m")
    if m == "FS" then ordinary c
    if m == "LL" then draw c
end FinaleRoundTest

def main := FinaleRoundTest.run
