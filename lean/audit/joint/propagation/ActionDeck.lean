import Protagonist.Action
import Protagonist.Input

/-! 九种正式配置使用各自的原始域，从初态推进至首张主人公牌。
    逐牌分别取 AHR 首轮剧作家的绝望和 LL.R12 最后一轮主人公的希望。 -/
namespace Audit.ActionDeck
open Lean Rule Machine Joint

def check (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw <| IO.userError why

def echo (x : String) := do
  IO.println x
  (← IO.getStdout).flush

def node (s : State) : IO Normal := do
  let some n ← IO.ofExcept (normalize Round.program s) | throw <| IO.userError "终局"
  return n

def first (n : Normal) : IO Label := do
  let [l] := n.page 0 1 | throw <| IO.userError "空域"
  return l

def walk (c : Json) : IO State := do
  let mut s ← IO.ofExcept (Flow.beginGame Round.program Round.extra c)
  for _ in [:50] do
    let n ← node s
    if n.node.key == "后手放置" then return s
    s ← IO.ofExcept (step Round.program s (← first n))
  throw <| IO.userError "未到放置"

def view (c : Json) (s : State) (a : String) : IO Target := do
  let wire ← IO.ofExcept (Protocol.groupedView Round.program s c a (a == "joint") s.log.length)
  let req := (wire.setObjVal! "audience" (.str a)).setObjVal! "authorized" (toJson (a == "joint"))
  let .accepted q ← IO.ofExcept (intake req) | throw <| IO.userError "未受理"
  check (exactView q.target s) "授权列与实际路径错位"
  return q.target

def config (c : Json) (m : String) : IO Unit := do
  let j ← walk c
  let n ← node j
  let card ← first n
  let s ← IO.ofExcept (step Round.program j card)
  let h ← node s
  let .pick [owner] := h.mode | throw <| IO.userError "原主缺失"
  let chosen ← first h
  let t ← IO.ofExcept (step Round.program s chosen)
  let mut sizes := []
  for a in ["0","1","2","joint"] do
    let q ← view c t a
    check (Action.cardTest (Action.prepare q j) j n card.values && Action.keep q j n card.values)
      "隐藏原值受限"
    let r := Action.rows q s h []
    check (r == (if a == "joint" || a == owner then [chosen.values] else h.dom.enumerate))
      s!"{m} {a} 本人牌"
    sizes := sizes ++ [r.length]
  echo s!"{m} 原步 {j.log.length+1}、{s.log.length+1} 原主 {owner} 原域 {h.dom.card} 四权限 {repr sizes}"

def faces : List (String × List String) :=
  [("J",["横向移动","竖向移动","斜向移动","禁止友好","禁止不安","不安+1","不安-1",
           "密谋+1","密谋+2","友好+1","绝望+1"]),
   ("0",["横向移动","竖向移动","禁止移动","禁止密谋","不安+1","不安+2","不安-1",
           "友好+1","友好+2","希望+1"])]

def place (c : Json) (s : State) (p k : String) : IO Bool := do
  let n ← node s
  let .cross a b := n.dom | throw <| IO.userError "无双因子"
  let some hand := a.enumerate.find? (·.contains (Action.card p k 1)) | return false
  let some dest := b.nth? 0 | throw <| IO.userError "无右列"
  let l := Label.mk n.mode (hand ++ dest)
  let t ← IO.ofExcept (step Round.program s l)
  let q ← view c t "joint"
  let x := Action.prepare q s
  check (Action.leftOK x n b.enumerate hand && Action.cardTest x s n l.values && Action.keep q s n l.values)
    s!"{p} {k} 正例"
  if p != "J" then
    let bad := [Action.card p k 2]
    check (!(Action.leftOK x n b.enumerate bad) &&
      !(Action.cardTest x s n (bad ++ dest)) && Action.rows q s n [] == [l.values])
      s!"{k} 编号未核"
  else
    check (!(q.any fun v => v.msgs.any fun m => m.1 == "暗置")) "幕后消息外泄"
  echo s!"点20 {p} {k} 牌号1"
  return true

def deck (cs : Array Json) : IO Unit := do
  let mut missing := faces.flatMap fun (p,ks) => ks.map (p,·)
  for moduleName in ["AHR","LL"] do
    if !missing.isEmpty then
      let some c := cs.find? fun j => (j.getObjValAs? String "m").toOption == some moduleName
        | throw <| IO.userError "制作缺失"
      let j ← walk c
      let h ← IO.ofExcept (step Round.program j (← first (← node j)))
      echo s!"{moduleName} 原始发牌"
      for (p,k) in missing do
        if ← place c (if p == "J" then j else h) p k then
          missing := missing.erase (p,k)
  check missing.isEmpty s!"缺牌 {repr missing}"

def run (args : List String) : IO Unit := do
  let .ok (.arr cs) := Json.parse (← IO.FS.readFile "tests/configs.json")
    | throw <| IO.userError "样例"
  for c in cs do
    let m ← IO.ofExcept (c.getObjValAs? String "m")
    if args.isEmpty || args.contains m then config c m
  if args.isEmpty || args.contains "deck" then deck cs

end Audit.ActionDeck

def main (args : List String) : IO Unit := Audit.ActionDeck.run args
