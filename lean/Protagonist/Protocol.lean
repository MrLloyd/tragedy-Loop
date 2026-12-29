import Protagonist.Schedule
import Protagonist.Boundary

namespace Joint
open Lean

abbrev Memory := Option Session
abbrev Reply := Memory × Json

def reject (old : Memory) (status why : String) : Reply :=
  (old,Json.mkObj [("status",.str status),("message",.str why),
    ("version",toJson (old.map (·.version))),("results",.arr #[])])

def commit (old : Memory) : Except String (Session × Json) → Reply
  | .ok (fresh,r) => (some fresh,r)
  | .error why => reject old "failed" why

theorem failed_keeps (old : Memory) (why : String) :
    (commit old (.error why)).1 = old := rfl

def versioned (old : Memory) (j : Json) : Except String Session := do
  let some s := old | throw "尚未建立会话"
  let v ← j.getObjValAs? Nat "version"
  unless v == s.version do throw "会话版本不匹配"
  return s

def handle (old : Memory) (j : Json) : Except String Reply := do
  let op ← j.getObjValAs? String "op"
  let work ← j.getObjValAs? Nat "work"
  unless work > 0 do throw "工作额度须为正整数"
  if op == "more" then
    objFields j ["op","work","version"]
    let s ← versioned old j
    return commit old (s.run work)
  unless op == "open" || op == "append" do throw "未知请求"
  let appending := op == "append"
  objFields j (["op","work","audience","views"] ++ if appending then ["version"] else [])
    ["authorized","choiceGroups","mode"]
  let mode ← if (j.getObjVal? "mode").isOk then j.getObjValAs? String "mode" else pure "normal"
  unless ["normal","auto","temporary"].contains mode do throw "未知查询方式"
  let base ← if appending then some <$> versioned old j else pure none
  if (← j.getObjValAs? String "audience") == "joint" then
    let vs ← j.getObjValAs? (List Json) "views"
    unless vs.all (fun v => (v.getObjVal? "seat").isOk) do throw "联合列需要显式席号"
  let parsed ← intake j
  let some (q,reason) := (match parsed with
    | .outside => none
    | .conflict q r => some (q,some r)
    | .accepted q => some (q,none)) | return reject old "outOfScope" "限初见或首轮正常复原至决战入口或直接终局"
  let marker := q.delivery
  if let some s := base then
    unless q.extendsOld s.plan.q && s.recorded.all (q.extendsOld ·) do
      throw "不可改写受众、初见、组或过去消息"
    if mode == "auto" && marker.logOnly && reason.isNone && s.reason.isNone then
      return (some {s with recorded := some q},Json.mkObj [("status",.str "recorded"),
        ("version",toJson s.version),("boundary",.str marker.tag),("results",.arr #[])])
  let version := (old.map (·.version)).getD 0 + 1
  let run := match reason with
    | some why => (Session.blocked q version why).run work
    | none => (Session.start q version ((base.map (·.saved)).getD [])).bind (·.run work)
  let (mem,reply) := commit old run
  if mode == "temporary" then
    return (old, ((reply.setObjVal! "version" .null).setObjVal! "temporary" (.bool true)).setObjVal!
      "boundary" (.str marker.tag))
  return (mem,reply.setObjVal! "boundary" (.str marker.tag))

def request (old : Memory) (line : String) : Reply :=
  match Json.parse line >>= handle old with
  | .ok ans => ans
  | .error _ => reject old "invalid" "请核对请求字段、授权、历史和版本"

def serve : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut old : Memory := none
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let (next,reply) := request old line
    stdout.putStrLn reply.compress
    stdout.flush
    old := next

end Joint
