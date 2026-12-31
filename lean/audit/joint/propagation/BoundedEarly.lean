import Protagonist.Protocol
import audit.joint.propagation.ActionMatrix

/-! 在原声明尚未展开时检查后段证据的实际增量。对照端沿所有单值原步
    找到首次新增反馈，遇多值或退回 200 停止。撤去后续目标必须保留。 -/
namespace Audit.BoundedEarly
open Lean Rule Machine Joint Audit.ActionMatrix

def runOne (base : State) (a : String) (i limit : Nat) : IO Bool := do
  let root := board base a i limit
  let act := label a i
  let domain ← normal root
  let s ← IO.ofExcept (step Round.program root act)
  let seats := ["0","1","2"]
  let old := view s seats
  let mut u := s
  let mut points := []
  check ((Frontier.remaining false old root domain []).contains act)
    s!"{a}{i} 声明即停时不应借未来信息"
  for _ in [:64] do
    let n ← normal u
    let [l] := n.labels | do
      IO.println s!"K.{a}/{i} {points} 后遇点 {n.node.point} 多值 保留"
      return false
    if n.node.point == 200 then
      IO.println s!"K.{a}/{i} {points} 后回到 200，授权列未变 保留"
      return false
    points := points ++ [n.node.point]
    u ← IO.ofExcept (step Round.program u l)
    let actual := view u seats
    if actual != old then
      -- 仅在新增消息之前插入一张与该步不符的盘面，不重排选择，也不动此前消息。
      let different : Msg := ("盘面",["阶段","=","9",";"])
      let wrong := (old.zip actual).map fun (x,y) => if x.msgs == y.msgs then y else
        {y with msgs := x.msgs ++ [different] ++ y.msgs.drop x.msgs.length}
      check (readable different && fits wrong s && !fits wrong u &&
        (Action.rows wrong root domain []).contains act.values &&
        EffectSupport.keep wrong root domain act.values && !Interval.keep wrong root domain act.values)
        s!"{a}{i} 差异未定位到确定段"
      check ((Frontier.remaining false actual root domain []).contains act &&
        !(Frontier.remaining false wrong root domain []).contains act &&
        !(Frontier.remaining true wrong root domain []).contains act)
        s!"{a}{i} 未连到实际前沿"
      let kinds := (old.zip actual).map fun (x,y) => (y.msgs.drop x.msgs.length).map Prod.fst
      IO.println s!"K.{a}/{i} 200→{points} 新收 {kinds} 声明时旧、实、错=留留删"
      return true
  throw (IO.userError s!"{a}{i} 未结束")

def verify : IO Unit := do
  let .ok (.arr cs) := Json.parse (← IO.FS.readFile "tests/configs.json")
    | throw (IO.userError "缺初态")
  let base ← IO.ofExcept (Flow.beginGame Round.program Round.extra cs[0]!)
  let mut found := 0
  for (a,i,n,_) in expected do
    if ← runOne base a i n then found := found+1
    (← IO.getStdout).flush
  check (expected.length == 46 && found > 0 && found < expected.length) "缺缩减或缺保留"
  IO.println s!"后效在点 200 首删 {found}，本次无差或遇多值 {expected.length-found}"

end Audit.BoundedEarly
