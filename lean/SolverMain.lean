import Inverse.Session
import Inverse.OpeningRun
open Lean Rule Inverse

private def audience : String → Result Audience
  | "0" => .ok .one0
  | "1" => .ok .one1
  | "2" => .ok .one2
  | "team" => .ok .team
  | _ => .error "只接受主人公 0、1、2 或 team"

private def indexOf (j : Json) (field : String) : Result Nat := do
  let s ← j.getObjValAs? String field
  match s.toNat? with
  | some n => return n
  | none => throw "索引须为十进制自然数字符串"

private def reply (xs : Hits) : Result Json := do
  for x in xs do
    if let .error e := x then throw e
  let ks := keys xs
  let configs ← ks.mapM fun k => do
    let some (.ok w) := xs.find? (fun x => x.toOption.any fun w => w.key == k)
      | throw "缺少候选代表"
    return w.config
  return Json.mkObj [("complete",.bool false),("keys",toJson ks),("configs",toJson configs)]

private def startTexts (j : Json) : Result (List String) :=
  match j.getObjVal? "starts" with
  | .ok v => fromJson? v
  | .error _ => .ok []

private def optionalNat (j : Json) (k : String) : Result (Option Nat) := do
  match j.getObjVal? k with
  | .error _ => return none
  | .ok v => return some (← v.getNat?)

private def openingReply (a : Audience) (h : String) (j : Json) : Result Json := do
  if (j.getObjVal? "starts").isOk || (j.getObjVal? "configs").isOk then
    throw "opening 只用授权历史，不接收起始剧本"
  let offset := (← optionalNat j "offset").getD 0
  let limit := (← optionalNat j "limit").getD 20
  let (p,hits) ← Opening.runQuery a h offset limit (← optionalNat j "round")
  let answer ← reply hits
  let cs ← answer.getObjValAs? (List Json) "configs"
  let templates ← cs.mapM Opening.template
  let result := answer.setObjVal! "configs" (toJson templates)
  return (result.setObjVal! "total" (toJson p.total)).setObjVal! "next" (toJson p.next)

def solveRequest (j : Json) : Result Json := do
  let op ← j.getObjValAs? String "op"
  if op == "encode" then
    let w ← j.getObjValAs? String "text"
    return Json.mkObj [("index",.str (toString (Inverse.encode w)))]
  let a ← audience (← j.getObjValAs? String "audience")
  let h ← normalizeHistory a (← j.getObjVal? "history")
  match op with
  | "opening" => openingReply a h j
  | "solve" => reply (stage a h (← startTexts j) (← j.getObjValAs? Nat "stage"))
  | "scan" =>
    let cs ← j.getObjValAs? (List Json) "configs"
    let k ← j.getObjValAs? Nat "depth"
    reply (cs.flatMap (scan a h k))
  | "cell" => reply (cell a h (← indexOf j "index") (← j.getObjValAs? Nat "depth"))
  | "round" => reply (roundHits a h (← indexOf j "round"))
  | _ => throw "未知求解操作"

/-- 普通查询不触碰会话。只有校验与片段输出同时成功才提交新进度。 -/
private def request (saved : Option Session) (j : Json) : Result (Option Session × Json) := do
  let op ← j.getObjValAs? String "op"
  if op != "begin" && op != "advance" then return (saved,← solveRequest j)
  let a ← audience (← j.getObjValAs? String "audience")
  let h ← normalizeHistory a (← j.getObjVal? "history")
  let d ← j.getObjValAs? Nat "stage"
  let (next,hits) ← if op == "begin" then
    Session.create a (← startTexts j) h d
  else do
    let some s := saved | throw "请先用 begin 开始求解"
    if (j.getObjVal? "starts").isOk then throw "续算不能重设 starts"
    s.advance a h d
  return (some next,← reply hits)

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut saved : Option Session := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match Json.parse line >>= request saved with
    | .ok (next,j) =>
      output.putStrLn j.compress
      saved := next
    | .error e => output.putStrLn (Json.mkObj [("error",.str e)]).compress
    output.flush
