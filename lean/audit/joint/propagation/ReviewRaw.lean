import Protagonist.Protocol

/-! 用同一原串和真实受理的两个公开头对照，另造已解码的库存冲突。
    直接交付已解码的完整模式票，不假装枚举到了该个体的首次 U 页号。 -/
namespace Audit.ReviewRaw
open Lean Rule Joint

def check (v : Bool) (reason : String) : Except String Unit := do
  unless v do throw reason

def query (j : Json) (loops len : Nat) (a : String := "0") : Except String Query := do
  let [v] ← j.getObjValAs? (List Json) "views" | throw "单席样本"
  let h ← v.getObjVal? "initial"
  let msgs ← v.getObjValAs? (List Json) "messages"
  let base := v.setObjVal! "initial" (h.setObjVal! "loops" (toJson loops))
  let input := (j.setObjVal! "views" (toJson [base.setObjVal! "messages" (toJson (msgs.take len))])).setObjVal!
    "audience" (toJson a)
  let .accepted q ← intake input | throw s!"未受理 {a} {loops} {len}"
  return q

def ticket (cfg : Json) : Session.Ticket :=
  ⟨cfg.compress,false,0,⟨.raw,2,[]⟩⟩

def run (j cfg : Json) : Except String Unit := do
  let q ← query j 2 6
  let ext ← query j 2 10
  let other ← query j 3 6
  let seat ← query j 2 6 "1"
  let c := cfg.setObjVal! "loops" (toJson (3 : Nat))
  let r ← Casting.parse c
  check (!FirstSupport.keep q r && FirstSupport.keep other r &&
         RawSupport.slots r && !CastFilter.invalid c.compress) "缺少仅由初见排除的合法串"
  let cards ← cfg.getObjValAs? (List Json) "roster"
  let x::xs := cards | throw "名单空"
  let role ← x.getObjVal? "role"
  let bad := cfg.setObjVal! "roster" (toJson ((x.setObjVal! "role" (role.setObjVal! "front" (.str "平民")))::xs))
  let t ← Casting.decode bad
  check (FirstSupport.keep q t && !RawSupport.slots t) "槽冲突未识别"
  let s ← Session.start q 1 []
  let a ← s.visit (ticket c)
  let b ← a.visit (ticket bad)
  check (b.table.entries.isEmpty && b.table.rejected.length == 2 &&
         b.ruledOut c.compress && b.ruledOut bad.compress) "两种原串拒绝没有形成独立证书"
  let continued ← b.resume (← Session.start ext 2 [])
  let reused ← (← continued.visit (ticket c)).visit (ticket bad)
  check (reused.table.entries.isEmpty && reused.table.rejected.length == 2) "合法续查重复证书"
  let opened ← Session.start other 2 []
  let alt ← Session.start seat 2 []
  check ((b.resume opened).toOption.isNone && (b.resume alt).toOption.isNone) "跨头或跨席流用证书"
  let fresh ← opened.visit (ticket c)
  let [entry] := fresh.table.entries | throw "重开缺少独立树"
  let .tested _ _ _ true := entry.tree | throw "同串在相容公开头下错误排除"
  check (!fresh.ruledOut c.compress && fresh.table.rejected.isEmpty) "新会话残留旧证书"

end Audit.ReviewRaw

def main : IO Unit := do
  let line := (← IO.FS.readFile "audit/joint/example.jsonl").splitOn "\n" |>.head!
  let j ← IO.ofExcept (Lean.Json.parse line)
  let f ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "audit/joint/fixtures/spent.json"))
  IO.ofExcept (Audit.ReviewRaw.run j (Joint.Key.fld f "config"))
  IO.println "同一合法原串在两个初见头下分别拒绝与保留，槽冲突提前拒绝，同头复用及跨席隔离通过。"
