import Protagonist.Protocol

/-! 仅在审计侧向实际 commit 传入失败。正常入口不含注入参数。 -/
open Lean Joint

private def check (ok : Bool) (why : String) : Except String Unit := do
  unless ok do throw why

private def verify (j : Json) : Except String Unit := do
  let views ← j.getObjValAs? (List Json) "views"
  let columns ← views.zipIdx.mapM fun (v,i) => do
    let msgs ← v.getObjValAs? (List Json) "messages"
    return (v.setObjVal! "messages" (toJson (msgs.take 6))).setObjVal! "seat" (.str (toString i))
  let init := Json.mkObj [("op",.str "open"),("work",toJson 1),("audience",.str "joint"),
                           ("authorized",.bool true),("views",toJson columns)]
  let (some old,reply) ← handle none init | throw "缺初始会话"
  check (old.version == 1 && !old.saved.isEmpty && !old.keys.isEmpty &&
         (← reply.getObjValAs? String "status") == "partial") "初始会话无证人"
  let next := Json.mkObj [("op",.str "more"),("version",toJson 1),("work",toJson 4)]
  let (some reference,expected) ← handle (some old) next | throw "缺无故障对照"
  let fault := "审计注入，处理一项后失败"
  let attempt := (old.run 1).bind fun _ => Except.error fault
  let (some prior,failed) := commit (some old) attempt | throw "故障后会话丢失"
  check ((← failed.getObjValAs? String "status") == "failed" &&
         (← failed.getObjValAs? String "message") == fault &&
         (← failed.getObjValAs? Nat "version") == 1 &&
         (← failed.getObjValAs? (List Json) "results").isEmpty) "故障未如实报告"
  check (prior.version == old.version && prior.keys == old.keys && prior.address == old.address &&
         prior.turn == old.turn && prior.saved.length == old.saved.length) "污染原会话"
  let (some after,actual) ← handle (some prior) next | throw "故障后无法续算"
  check (actual == expected && after.keys == reference.keys && after.address == reference.address &&
         after.turn == reference.turn) "故障后续算与无故障分支不同"
  let (empty,e) := commit none (.error fault)
  check (empty.isNone && (← e.getObjVal? "version") == .null) "无初态故障写入版本"

def main : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "audit/joint/fixtures/same.json"))
  IO.ofExcept (verify j)
  IO.println "故障前后会话、游标及后续输出一致"
