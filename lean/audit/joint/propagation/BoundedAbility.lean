import Protagonist.Protocol
import audit.joint.propagation.ActionMatrix

/-! 单独用共同的局部代入，沿声明后的正式后继核验。原验收入口独立保留。
    执行方式见 BoundedMore.py。 -/
namespace Audit.BoundedAbility
open Lean Rule Machine Joint Audit.ActionMatrix

def pathFields (s t : State) :=
  (t.now.filter fun p => s.now.lookup p.1 != some p.2).map Prod.fst

/-- 分别锁定效果路径、必须改变的字段以及主人公收到的结果种类。 -/
def required (a : String) (i : Nat) : List Nat × List String × List String :=
  match a,i with
  | "局外人",_ | "职员",_ | "教主",2 | "教师",2 | "鉴别员",2 | "巫女",2 | "大人物",_ =>
    ([203],["revealed"],["揭示"])
  | "临时工？",_ => ([203],["revealed","adds"],["揭示"])
  | "模仿犯",_ => ([203],[],["同身份"])
  | "神灵",1 | "刑警",1 => ([203],[],["当事人"])
  | "妹妹",_ => ([205,228,229,230],["outerUse"],["友好声明"])
  | "AI",_ => ([303,310,311,314],["callTitle","called"],[])
  | "手下",_ => ([203],["eventBan"],[])
  | "从者",_ => ([203],["protection"],[])
  | "幻想",1 => ([203],["moves","loc"],[])
  | "幻想",2 => ([203],["loc"],[])
  | "仙人",_ => ([211,212,213],["hermit","revived","dead","followTargets"],[])
  | "UP主",_ => ([209],["removes","adds"],["选择"])
  | "小女孩",1 | "医生",2 => ([203],["free"],[])
  | "小女孩",2 => ([203],["moves"],[])
  | "军人",2 => ([203],["soldier"],[])
  | "异界人",1 => ([215],["deathRequests","actualDeaths","dead"],[])
  | "异界人",2 => ([212],["revived","dead"],[])
  | "学者",_ => ([210,231,232],["removes","meter"],[])
  | "班长",_ => ([203],["zones"],[])
  | "情报商",_ => ([208],[],["公开X","声明X"])
  | "鉴别员",1 | "转校生",_ => ([203],["adds","removes"],[])
  | "神灵",2 | "巫女",1 | "男学生",_ | "女学生",_ | "偶像",1 | "护士",_ =>
    ([203],["removes"],[])
  | "医生",1 | "刑警",2 | "军人",1 | "教主",1 | "上位存在",_ | "大小姐",_ | "偶像",2 |
    "教师",1 | "媒体人",_ => ([203],["adds"],[])
  | _,_ => ([],[],[])

def point (s : State) (n : Normal) (l : Label) (t : State) : IO Unit := do
  for ids in [["0"],["1"],["2"],["0","1","2"]] do
    let q := view t ids
    let old := view s ids
    check ((Frontier.remaining false q s n []).contains l &&
       (Frontier.remaining true q s n []).contains l &&
       !(Frontier.remaining false q s n [l]).contains l)
      s!"点 {n.node.point} {ids} 后继或已访有误"
    check (EffectSupport.keep old s n l.values == (old == q))
      s!"点 {n.node.point} {ids} 未收反馈被越过"

def one (base : State) (a : String) (i limit : Nat) : IO Unit := do
  let start := board base a i limit
  let applied := label a i
  let mut s := start
  let mut trace := []
  let mut fields := []
  let mut messages := []
  let mut returned := false
  for k in [:80] do
    let n ← normal s
    if n.node.point == 200 && k > 0 then
      check (!n.accepts applied && s.now.lookup "friendUses" != start.now.lookup "friendUses")
        s!"{a}{i} 限次未被读到"
      returned := true
      break
    let some l := if k == 0 then some applied else (n.page 0 1).head?
      | throw (IO.userError s!"{a}{i} {n.node.point} 无标签")
    let t ← IO.ofExcept (step Round.program s l)
    if n.node.point == 201 then
      check (s.now.lookup "friendUses" != t.now.lookup "friendUses" &&
        s.now.lookup "completed" != t.now.lookup "completed") s!"{a}{i} 未登记"
    point s n l t
    trace := trace ++ [n.node.point]
    if k > 1 then
      fields := fields ++ pathFields s t
      let some e := t.log.getLast? | throw (IO.userError "无后继消息")
      let col := project "0" e.messages
      if n.node.point == 209 then
        check (col.contains ("选择",[])) "UP主空参选择缺失"
      messages := messages ++ col.map Prod.fst
    s := t
  check (trace.take 3 == [200,201,202] && trace.contains 218 && returned)
    s!"{a}{i} 未完成 {trace}"
  let (points,changed,sent) := required a i
  check (!points.isEmpty && points.all trace.contains && changed.all fields.contains &&
    sent.all messages.contains) s!"{a}{i} 差异 {trace} {fields} {messages}"
  IO.println s!"K.{a}/{i} {trace} {fields.eraseDups} {messages.eraseDups}"
  (← IO.getStdout).flush

def matrix : IO Unit := do
  let .ok (.arr cs) := Json.parse (← IO.FS.readFile "tests/configs.json")
    | throw (IO.userError "缺初态")
  let base ← IO.ofExcept (Flow.beginGame Round.program Round.extra cs[0]!)
  let mut misses := []
  for (a,i,n,_) in expected do
    try one base a i n
    catch e =>
      IO.println s!"{a}{i} {e}"
      misses := misses ++ [(a,i)]
  check (expected.length == 46 && misses.isEmpty) s!"未通过 {repr misses}"

end Audit.BoundedAbility
