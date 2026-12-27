import HistoryRules.Entry

/-! 传输只接授权历史、枚举参数和可选的候选文本。 -/
namespace HistoryRules.Wire
open Lean Rule Inverse

def audience : String → Result Audience
  | "0" => .ok .one0
  | "1" => .ok .one1
  | "2" => .ok .one2
  | "team" => .ok .team
  | _ => .error "只接受主人公 0、1、2 或 team"

def reply (xs : Hits) (counts : Counts) (sharedExpressions : Nat) : Result Json := do
  for x in xs do
    if let .error e := x then throw e
  let ks := keys xs
  let configs ← ks.mapM fun k => do
    let some (.ok w) := xs.find? (fun x => x.toOption.any fun w => w.key == k)
      | throw "缺少候选代表"
    return w.config
  let stats := (toJson counts).setObjVal! "expressions" (toJson sharedExpressions)
  return Json.mkObj [("complete",.bool false),("keys",toJson ks),
    ("configs",toJson configs),("stats",stats)]

def ask (saved : Option Saved) (op : String) (a : Audience) (h : String) (d : Nat)
    (starts : Option (List String)) : Result ResultSet := do
  match op with
  | "begin" | "solve" => beginAt worker a (starts.getD []) h d
  | "advance" =>
    let some s := saved | throw "请先用 begin 开始求解"
    if starts.isSome then throw "续算不能重设 starts"
    resumeAt worker s a h d
  | _ => throw "只接受 solve、begin、advance"

/-- 对真实分派的成功值核对受众、起点、阶段、未来覆盖和本次返回键。 -/
theorem ask_ok {saved op a h d starts z} (ok : ask saved op a h d starts = .ok z) :
    z.Ok a (if op = "advance" then (saved.map Saved.starts).getD [] else starts.getD []) h d := by
  unfold ask at ok
  split at ok
  · exact start_iff ok
  · exact start_iff ok
  · cases saved with
    | none => contradiction
    | some s =>
      cases starts with
      | none => exact continue_iff (s := s) ok
      | some => contradiction
  · contradiction

def request (saved : Option Saved) (j : Json) : Result (Option Saved × Json) := do
  let op ← j.getObjValAs? String "op"
  let a ← audience (← j.getObjValAs? String "audience")
  let h ← normalizeHistory a (← j.getObjVal? "history")
  let d ← j.getObjValAs? Nat "stage"
  let starts ← match j.getObjVal? "starts" with
    | .ok v => (fromJson? (α := List String) v).map some
    | .error _ => pure none
  let result ← ask saved op a h d starts
  let body ← reply result.hits result.counts result.expressions
  return (if op == "solve" then saved else some result.saved,body)

def loop {α : Type} (handle : Option α → Json → Result (Option α × Json)) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut saved := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match Json.parse line >>= handle saved with
    | .ok (next,j) =>
      output.putStrLn j.compress
      saved := next
    | .error e => output.putStrLn (Json.mkObj [("error",.str e)]).compress
    output.flush

end HistoryRules.Wire
