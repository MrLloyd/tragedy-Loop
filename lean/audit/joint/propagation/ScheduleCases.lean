import Protagonist.Protocol

open Lean Joint

namespace Audit.Schedule
def check (ok : Bool) (why : String) : Except String Unit := do
  unless ok do throw why

def short (j : Json) (n : Nat) : Except String Json := do
  let [v] ← j.getObjValAs? (List Json) "views" | throw "需要单席输入"
  let msgs ← v.getObjValAs? (List Json) "messages"
  return j.setObjVal! "views" (toJson [v.setObjVal! "messages" (toJson (msgs.take n))])

def append (j : Json) (n version : Nat) (mode : String) : Except String Json := do
  let q ← short j n
  return ((q.setObjVal! "op" (.str "append")).setObjVal! "version" (toJson version)).setObjVal!
    "mode" (.str mode)

def submit (old : Memory) (line : Json) (status : String) : Except String Session := do
  let (some s,reply) := request old line.compress | throw s!"会话未建立 {status}"
  check (Key.fld reply "status" == .str status) s!"答复不符 {status}，实际为 {reply.compress}"
  return s

def pages (s : Session) := s.recovery.map fun x => (x.origin.version,x.turn)

def counter (s : Session) :=
  (s.version,s.turn,s.table.consumed,s.prior,pages s,s.saved.length,s.table.entries.length,
    s.table.trial.newest.length,s.table.deferred.length,s.table.rejected.length)

def checkProtocol (j : Json) : Except String Unit := do
  let first ← submit none (← short j 6) "partial"
  check (first.turn == 1 && !first.saved.isEmpty && first.backlog == 0) "首版工作缺失"
  let tmp ← submit (some first) (← append j 10 1 "temporary") "partial"
  check (counter tmp == counter first) "临查提交到正常会话"
  let auto ← submit (some tmp) (← append j 11 1 "auto") "recorded"
  check (counter auto == counter first && auto.recorded.isSome) "自动记录改变调度"
  let stale ← submit (some auto) (← append j 9 1 "normal") "invalid"
  check (counter stale == counter first && stale.recorded.isSome) "回写历史改变调度"
  let next ← submit (some stale) (← append j 11 1 "normal") "partial"
  check (next.turn == 1 && next.table.consumed == 1 && next.prior.isEmpty &&
    pages next == [(2,0)]) "应先处理继承原串，再复核原计划位置"
  let retry ← submit (some next) (← append j 11 2 "normal") "partial"
  check (retry.turn == 1 && retry.table.consumed == 1 &&
    pages retry == [(2,0),(3,0)]) "连续追加丢失未轮到的旧位置"
  let more := fun w => Json.mkObj [("op",.str "more"),("version",toJson 3),("work",toJson w)]
  let paused ← submit (some retry) (more (1 : Nat)) "partial"
  check (paused.turn == 1 && paused.table.consumed == 2 &&
    pages paused == [(3,0)]) "复核一项计费异常"
  let done ← submit (some paused) (more (2 : Nat)) "partial"
  check (done.turn == 2 && done.table.consumed == 3 && done.backlog == 0) "跨越恢复边界计费异常"
  let fresh ← submit (some done) (← short j 6) "partial"
  check (fresh.version == 4 && fresh.turn == 1 && fresh.backlog == 0 &&
    fresh.table.consumed == 0 && fresh.anchors.isEmpty) "重开带入旧会话"

/-- 小计划无制作位，专门检验原位空洞、原串和跨版的欠账。 -/
def miniature (q : Query) (v : Nat) : Session :=
  {Session.blocked q v "" with reason := none}

def checkPages (q : Query) : Except String Unit := do
  let a := miniature q 1
  let old := {a with turn := 3, table := {a.table with deferred :=
    [⟨⟨a.origin,1⟩,"测试复查二"⟩,⟨⟨a.origin,0⟩,"测试复查一"⟩]}}
  let b ← old.resume (miniature q 2)
  check (pages b == [(1,0),(1,1),(2,0),(2,1),(2,2)]) "旧暂缓与已消费位置重排"
  let c ← (← b.advance 1).resume (miniature q 3)
  check (pages c == [(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2)]) "未完复核丢失"
  let before ← c.advance 3
  let .ticket k := before.pick | throw "原串丢失"
  check (!k.fast && k.depth == 0 && k.w == "") "原串变成快速票"
  let after ← c.advance 7
  check (after.turn == 3 && after.table.consumed == 7 && after.table.entries.length == 1 &&
    after.backlog == 0 && after.table.deferred.isEmpty) "同串重复解析或复核计费异常"
  let more ← after.advance 1
  check (more.turn == 4 && more.table.consumed == 7) "恢复后普通位置错乱"

def ticket (w : String) (fast : Bool := false) : Session.Ticket :=
  ⟨w,fast,0,Session.originalAddress 2⟩

def checkRaw (q : Query) (cfg : Json) : Except String Unit := do
  let s := miniature q 1
  let malformed ← s.visit (ticket "{")
  let decoded ← malformed.visit (ticket "{}")
  let [d,p] := decoded.table.entries | throw "原诊断缺失"
  let .syntaxError _ := p.tree | throw "解析树诊断变更"
  let .invalid _ _ := d.tree | throw "解码诊断变更"
  let bad := (cfg.setObjVal! "loops" (toJson 0)).compress
  let good := cfg.compress
  check (CastFilter.invalid bad && !CastFilter.invalid good) "F2 对照样本错误"
  let rejected ← decoded.visit (ticket bad)
  check (rejected.ruledOut bad && rejected.table.entries.length == 2 &&
    rejected.table.rejected.length == 1) "应提前拒绝且不伪造完整诊断"
  let resumed ← rejected.resume (miniature q 2)
  let reused ← resumed.visit (ticket bad true)
  check (reused.ruledOut bad && reused.table.entries.length == 2 &&
    reused.table.rejected.length == 1 && (Joint.Init.lookup bad reused.table.entries).isNone)
    "跨版重复解码或复用了错误的诊断"
  let accepted ← reused.visit (ticket good)
  let t::_ := accepted.table.entries | throw "有效串缺少原树"
  let .tested _ _ _ _ := t.tree | throw "有效串跳过初见核验"
  let again ← accepted.visit (ticket good)
  check (again.table.entries.length == 3 && !again.ruledOut good &&
    (Joint.Init.lookup good again.table.entries).isSome) "有效串重复解析"

def verify (j cfg : Json) : Except String Unit := do
  let .accepted q ← intake (← short j 6) | throw "基础输入未受理"
  checkPages q
  checkRaw q cfg
  checkProtocol j

end Audit.Schedule

def main : IO Unit := do
  let line := (← IO.FS.readFile "audit/joint/example.jsonl").splitOn "\n" |>.head!
  let j ← IO.ofExcept (Json.parse line)
  let f ← IO.ofExcept (Json.parse (← IO.FS.readFile "audit/joint/fixtures/spent.json"))
  IO.ofExcept (Audit.Schedule.verify j (Key.fld f "config"))
  IO.println "连续追加、临查、记录、拒收、重开、原位计费、U 解析与 F2 独立缓存均通过。"
