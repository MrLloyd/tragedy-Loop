import Protagonist.Protocol

/-! 对两条同位置异牌面的真实原始边，先核四权限投影的相等与差异。
    联合列补明示席号后再交正式请求，拒绝把内部资料夹带进协议。 -/
namespace Audit.Access
open Lean Rule Rule.Machine Joint

def demand (ok : Bool) (reason : String) : Except String Unit := do
  unless ok do throw reason

def prepare (cfg : Json) : Except String State := do
  let mut s ← Flow.beginGame Round.program Round.extra cfg
  for _ in [:14] do
    let some n ← normalize Round.program s | throw "准备段异常"
    let [l] := n.page 0 1 | throw "首行缺失"
    s ← step Round.program s l
  return s

def wire (cfg : Json) (a : String) (s : State) : Except String Json := do
  let joint := a == "joint"
  let input ← Protocol.groupedView Round.program s cfg a joint s.log.length
  let views ← input.getObjValAs? (List Json) "views"
  let seats ← seatsFor a joint
  let vs := (seats.zip views).map fun (id,row) => row.setObjVal! "seat" (.str id)
  let line := (input.setObjVal! "views" (toJson vs)).setObjVal! "audience" (.str a)
  let line := (line.setObjVal! "authorized" (toJson joint)).setObjVal! "work" (toJson (1:Nat))
  let line := line.setObjVal! "op" (.str "open")
  let .accepted q ← intake line | throw "合法输入不受理"
  demand (exactView q.target s) "真实输入失配"
  return line

def reject (j : Json) : Bool :=
  let r := request none j.compress
  r.1.isNone && Key.fld r.2 "status" == .str "invalid" && Key.fld r.2 "results" == .arr #[]

def test (cfg : Json) : Except String Unit := do
  let s ← prepare cfg
  let some n ← normalize Round.program s | throw "无放置域"
  demand (n.node.point == 20 && n.mode == .pick ["1"]) "原主不符"
  let [l] := n.page 0 1 | throw "首行缺失"
  let some r := (n.page 1 32).find? (fun v => v != l && v.values.drop 1 == l.values.drop 1) |
    throw "缺少同位置换牌"
  let a ← step Round.program s l
  let b ← step Round.program s r
  for who in ["0","1","2","joint"] do
    let first ← wire cfg who a
    let second ← wire cfg who b
    let omitted := who == "0" || who == "2"
    demand ((first.compress == second.compress) == omitted) s!"{who} 投影错误"
    let .accepted x ← intake first | throw "首份受理失败"
    let .accepted y ← intake second | throw "次份受理失败"
    demand ((x == y) == omitted) s!"{who} 输入解码错误"
    demand (exactView x.target b == omitted) s!"{who} 没有按授权读值"
    demand ((Frontier.remaining false x.target s n []).contains r == omitted)
      s!"{who} 同一暗置牌背的传播读取越权或漏读"
  let j ← wire cfg "joint" a
  let one ← wire cfg "0" a
  let [v] ← one.getObjValAs? (List Json) "views" | throw "单席列长度"
  let rows ← j.getObjValAs? (List Json) "views"
  let head ← v.getObjVal? "initial"
  let secret := v.setObjVal! "initial" (head.setObjVal! "secret" cfg)
  for bad in [j.setObjVal! "authorized" (toJson false),j.setObjVal! "views" (toJson rows.reverse),
      one.setObjVal! "views" (toJson rows),one.setObjVal! "config" cfg,
      one.setObjVal! "views" (toJson [secret]),one.setObjVal! "audience" (.str "J"),
      one.setObjVal! "choiceGroups" (toJson [[(0 : Nat)]])] do
    demand (reject bad) "非法授权没有被拒收"
  for good in [one,j] do
    let (some _,reply) := request none good.compress | throw "真实查询未开局"
    demand (Key.fld reply "status" == .str "partial") "查询未返回部分结果"

end Audit.Access

def main : IO Unit := do
  let .ok (.arr cs) := Lean.Json.parse (← IO.FS.readFile "tests/configs.json") |
    throw (IO.userError "输入缺失")
  let some cfg := cs.find? (fun j => Joint.Key.fld j "m" == .str "FS") |
    throw (IO.userError "FS 缺失")
  IO.ofExcept (Audit.Access.test cfg)
  IO.println "同一牌背换牌面，四权限真实剩余域、七种拒收、单席及联合开局通过。"
