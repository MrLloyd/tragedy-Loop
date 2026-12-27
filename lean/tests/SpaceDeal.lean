import Rules.DealSafetyReach

open Lean Rule Rule.Machine Rule.Space.Cost Rule.Deal.Evidence

#print axioms Rule.Deal.Evidence.node_checks
#print axioms Rule.Deal.Evidence.reachable_locations
#print axioms Rule.Deal.Evidence.reachable_placement

namespace DealTest

def assertTrue (p : Bool) (tag : String) : IO Unit :=
  unless p do throw (IO.userError tag)

def modify (j : Json) (k : String) (x : Json) : Json :=
  match j with | .obj t => .obj (t.insert compare k x) | _ => j

def card (owner kind : String) :=
  V.pair (.key "席" owner) (.pair (.key "牌" kind) (.n 1))

def placement (p : String) (spot : String) : Label :=
  let (cards,locations) := if p == "J" then
    (["竖向移动","不安+1","横向移动"],["医院","神社","都市"]) else (["禁止密谋"],[spot])
  ⟨.pick [p],cards.map (card p) ++ locations.map (V.key "位置")⟩

def available (s : State) : IO Unit := do
  let some (.many .seq _ zones) := s.now.lookup "zones" | throw (IO.userError "无牌区")
  for p in ["0","1","2"] do
    assertTrue (zones.contains (.pair (card p "禁止密谋") Deal.handValue)) (p ++ " 禁密未回手")
  for face in ["竖向移动","不安+1","横向移动"] do
    assertTrue (zones.contains (.pair (card "J" face) Deal.handValue)) ("J 未回手 " ++ face)

def route (p : Program) (t : Table) (h : certify p = .ok t) (config : Json) : IO Unit := do
  let start ← IO.ofExcept (Flow.beginGame p Round.extra config)
  let mut s := start
  let mut inputs := []
  let first := ["首队长","商议","轮初任意"]
  let plays := ["后手放置","放置0","放置1","放置2"]
  let stages := first ++ plays ++ ["五任意","六友好","九任意"] ++ plays
  let mut days := 0
  for k in stages do
    let .ok r := expandCertified p t h s [] | throw (IO.userError ("补步失败 " ++ k))
    s := r.state
    let some n ← IO.ofExcept (normalize p s) | throw (IO.userError ("提前终局 " ++ k))
    assertTrue (n.node.key == k) (s!"预期 {k} 实际 {n.node.key}")
    let some defaultInput := (n.page 0 1).head? | throw (IO.userError ("空域 " ++ k))
    if k == "后手放置" then
      available s
      days := days + 1
    let l ← if plays.contains k then do
        let .pick [owner] := n.mode | throw (IO.userError "放置非单席")
        let whereAt := if k == "放置0" then "医院" else if k == "放置1" then "神社" else "都市"
        pure (placement owner whereAt)
      else pure defaultInput
    assertTrue (n.accepts l) ("标签错误 " ++ k ++ " " ++ reprStr l)
    s ← IO.ofExcept (step p s l)
    inputs := inputs ++ [l]
  let .ok rest := expandCertified p t h s [] | throw (IO.userError "次日回收失败")
  s := rest.state
  available s
  assertTrue (days == 2 && s.now.lookup "day" == some (.n 2)) "未走完两日"
  let .ok whole := expandCertified p t h start inputs | throw (IO.userError "补步不合")
  assertTrue (s == whole.state && whole.labels == s.log.map Event.label) "从初态补步不合"
  IO.println s!"真实制作连续两日，{days*4} 次放置，每人按原序号回收，逐步与补步共 {s.log.length} 步。"

def run : IO Unit := do
  let p := Round.program
  let some n := p.nodes.find? (·.key == "回收") | throw (IO.userError "无回收")
  let deleted := {n with effect := {n.effect with patch := n.effect.patch.filter (·.1 != "zones")}}
  let missing := {n with effect := {n.effect with exits := []}}
  let loose := {n with effect := {n.effect with exits := Flow.next "断开的入口"}}
  IO.ofExcept (verifyNode p deleted)
  assertTrue (!nodeOK deleted) "漏回收未被真实写地址证书检出"
  let .error _ := verifyNode p missing | throw (IO.userError "删出口通过")
  let .error _ := verifyNode p loose | throw (IO.userError "缺续点通过")
  IO.println "删回收仍类型正确，实物保持证书拒绝。删出口和断开续点均被静态检查拒绝。"
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "无配置")
  let some fs := rows[0]? | throw (IO.userError "无 FS")
  let cfg := modify (modify fs "days" (toJson 2)) "calendar" (.arr #[])
  match h : certify p with
  | .ok t => route p t h cfg
  | .error e => throw (IO.userError e)
end DealTest

def main := DealTest.run
