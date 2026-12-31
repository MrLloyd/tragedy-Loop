import Protagonist.Protocol

/-! 探针只从实际入口取受理查询、票、前沿及日志。
    负测变体在独立临时链接中注入，生产定义不依赖本文件。 -/
namespace Audit.ReviewFault
open Lean Rule Rule.Machine Joint

def check (h : Bool) (reason : String) : Except String Unit := do
  unless h do throw reason

def short (j : Json) (n : Nat) : Except String Json := do
  let [v] ← j.getObjValAs? (List Json) "views" | throw "单席样本"
  let msgs ← v.getObjValAs? (List Json) "messages"
  return j.setObjVal! "views" (toJson [v.setObjVal! "messages" (toJson (msgs.take n))])

def accepted (j : Json) : Except String Query := do
  let .accepted q ← intake j | throw "未受理"
  return q

def dual (j : Json) : Except String Json := do
  let input ← short j 6
  let q ← accepted input
  let base ← Session.start q 1 []
  let some cfg := base.initial.get 0 | throw "缺少第零候选"
  let some s := (request none input.compress).1 | throw "缺少真实开局"
  let t ← s.advance 1
  let w := cfg.compress
  let code := w.toList.foldr (fun c n => c.toNat + UInt32.size * n) 0
  let encoded := writing w.length code
  check (encoded == w) "U 写法改变"
  -- 原串高位按 writing_surj 和 fair 对应。仅把已解码的真实串及原深度交给 visit。
  let u ← t.visit ⟨encoded,false,4,⟨.raw,2,[]⟩⟩
  let inspect := fun a => match a with
    | Session.Selection.ticket k => k.w == w && k.fast
    | _ => false
  return Json.mkObj [("hint",toJson (inspect base.pick)),("structure",toJson (inspect s.pick)),
    ("restored",toJson (u.saved.any fun x => x.writing == w)),("keys",toJson u.keys.length),
    ("before",toJson t.keys.length),("deferred",toJson t.table.deferred.length)]

def domains (j : Json) : Except String Json := do
  let q ← accepted j
  let s ← Session.start q 1 []
  let mut candidates := 0
  let mut denied := 0
  let mut legal := 0
  for i in [:24] do
    if let some cfg := s.initial.get i then
      candidates := candidates+1
      let expected := (Casting.parse cfg).isOk
      if expected then legal := legal+1
      if let some none := Session.selectCandidate q s.origin 0 i then denied := denied+1
  return Json.mkObj [("candidates",toJson candidates),("denied",toJson denied),("legal",toJson legal)]

def republish (j : Json) : Except String Json := do
  let input ← short j 10
  let app := ((← short j 11).setObjVal! "op" (.str "append")).setObjVal! "version" (toJson 1)
  let (some s,_) := request none input.compress | throw "首版未受理"
  let (some t,_) := request (some s) app.compress | throw "追加未受理"
  let (some fresh,_) := request none (← short j 11).compress | throw "重开未受理"
  return Json.mkObj [("old",toJson s.keys.length),("append",toJson t.keys.length),
    ("reopen",toJson fresh.keys.length),("same",toJson (t.keys == fresh.keys)),
    ("oldNodes",toJson (s.table.decks.flatMap fun x => x.2.ordered).length),
    ("newNodes",toJson (t.table.decks.flatMap fun x => x.2.ordered).length)]

def progress (j : Json) : Except String Json := do
  let q ← accepted (← short j 6)
  let s ← Session.start q 1 []
  let some cfg := s.initial.get 0 | throw "缺少第零候选"
  let mut prior ← Flow.beginGame Round.program Round.extra cfg
  let mut blocked := 0
  let mut early := 0
  let mut actual := 0
  for _ in [:9] do
    let some n ← normalize Round.program prior | throw "过早终局"
    let l::_ := n.page 0 1 | throw "无首行"
    let next ← step Round.program prior l
    let wire ← Protocol.groupedView Round.program prior cfg "0" false prior.log.length
    if let .accepted h ← intake (wire.setObjVal! "audience" (.str "0")) then
      let original := fits h.target next
      if !original then
        blocked := blocked + 1
        let keep := Action.cardTest (Action.prepare h.target prior) prior n l.values
        if !keep then early := early + 1
        let seen := Frontier.remaining false h.target prior n []
        if !seen.contains l then actual := actual + 1
    prior := next
  return Json.mkObj [("expected",toJson blocked),("actual",toJson actual),("early",toJson early)]

open Joint.Support Joint.Support.Network

def axes (a : String) : Axis := (a,["0","1"])
def wake : Json :=
  let t := Factor.binary "甲乙" (axes "甲") (axes "乙") (by decide) (· == ·)
  let r := Factor.binary "乙丙" (axes "乙") (axes "丙") (by decide) (· == ·)
  let z := Factor.unary "丙取一" (axes "丙") (· == "1")
  let initial := seed (["甲","乙","丙"].map axes)
  let tables := [t,r,z]
  let out := run (build 0 initial tables)
  Json.mkObj [("trail",toJson out.trail.length),("remaining",toJson out.domain.length),
    ("joint",toJson (support 0 initial tables []).isSome)]

def silent (cs : Array Json) : Except String Json := do
  for cfg in cs do
    let mut s ← Flow.beginGame Round.program Round.extra cfg
    for i in [:140] do
      let some n ← normalize Round.program s | break
      let l::_ := n.page 0 1 | throw "缺失原始首行"
      if n.dom.card ≥ 2 && n.dom.card ≤ 250 then
        let wire ← Protocol.groupedView Round.program s cfg "0" false s.log.length
        if let .accepted q ← intake (wire.setObjVal! "audience" (.str "0")) then
          let mut seen := []
          for x in n.page 0 n.dom.card do
            let t ← step Round.program s x
            if exactView q.target t then seen := x::seen
            if seen.eraseDups.length ≥ 2 then
              let kept := Frontier.remaining false q.target s n []
              let count := (seen.eraseDups.filter kept.contains).length
              return Json.mkObj [("module",Key.fld cfg "m"),("parent",toJson i),
                ("pc",toJson n.node.point),("expected",toJson 2),("actual",toJson count)]
      s ← step Round.program s l
  throw "未找到实录静默兄弟"

end Audit.ReviewFault

def main (args : List String) : IO Unit := do
  let line := (← IO.FS.readFile "audit/joint/example.jsonl").splitOn "\n" |>.head!
  let j ← IO.ofExcept (Lean.Json.parse line)
  let .ok (.arr cs) := Lean.Json.parse (← IO.FS.readFile "tests/configs.json") |
    throw (IO.userError "缺失配置")
  for arg in args do
    let value ← IO.ofExcept <| match arg with
      | "dual" => Audit.ReviewFault.dual j
      | "domains" => Audit.ReviewFault.domains j
      | "progress" => Audit.ReviewFault.progress j
      | "renew" => Audit.ReviewFault.republish j
      | "silent" => Audit.ReviewFault.silent cs
      | "wake" => .ok Audit.ReviewFault.wake
      | _ => .error "无此验收"
    IO.println ((Lean.Json.mkObj [(arg,value)]).compress)
    (← IO.getStdout).flush
