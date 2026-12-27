import HistoryRules.Protocol

/-! 仅验收使用。预先重放给定的测试前缀，计时不含重放与初始化。
    此可执行文件与面向用户的求解入口分开。 -/
namespace HistoryRules.Test
open Lean Rule Rule.Machine Inverse Inverse.Incremental

structure Fixture where
  audience : Audience
  jobs : Forest audience

private def prepare (a : Audience) (j : Json) : Result (Job a) := do
  let c ← j.getObjVal? "config"
  let r ← Casting.parse c
  let labels ← j.getObjValAs? (List Json) "labels"
  let s ← labels.foldlM (Protocol.takeStep Round.program) (← start c)
  return .hold (node a ⟨scriptKey r,c⟩ s) (← j.getObjValAs? Nat "budget")

private def reference (h : String) (fixture : Fixture) :=
  output h (fixture.jobs.flatMap (resume h))

private def witness (h : String) {a : Audience} : Job a → Result Bool
  | .seen _ => throw "测试输入必须为暂停记录"
  | .hold x b => do
    let fs ← (probe plan shared h x emptyMemo b).proofFields
    return fs.isSome

def request (session : Option Fixture) (j : Json) : Result (Option Fixture × Json) := do
  let op ← j.getObjValAs? String "op"
  if op == "load" then
    let a ← Wire.audience (← j.getObjValAs? String "audience")
    let entries ← j.getObjValAs? (List Json) "entries"
    let jobs ← entries.mapM (prepare a)
    return (some ⟨a,jobs⟩,toJson jobs.length)
  let some f := session | throw "请先读测试前缀"
  let h ← normalizeHistory f.audience (← j.getObjVal? "history")
  match op with
  | "probe" => return (session,toJson (← f.jobs.mapM (witness h)))
  | "original" => return (session,← Wire.reply (reference h f) {} 0)
  | "optimized" =>
    let y := run worker h f.jobs
    return (session,← Wire.reply y.hits y.counts y.expressions)
  | _ => throw "未知的对照操作"

end HistoryRules.Test

def main : IO Unit := HistoryRules.Wire.loop HistoryRules.Test.request
