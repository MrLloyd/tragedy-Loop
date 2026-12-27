import Rules.Round
import Rules.Driver

open Lean Rule

/-- Inverse of Protocol.render on the declared state schema. -/
def decodeCell (t : Ty) (j : Json) : Result V := do
  match t with
  | .nat => return .n (← j.getNat?)
  | .bit => return .b (← j.getBool?)
  | .key s => return .key s (← j.getStr?)
  | .pair a b => return .pair (← decodeCell a (← j.getArrVal? 0)) (← decodeCell b (← j.getArrVal? 1))
  | .many k a => return .many k a (← (← j.getArr?).toList.mapM (decodeCell a))
  | .opt a => if j == .null then return .null a else return .just (← decodeCell a j)

def project (j : Json) : Result Json := do
  let raw ← j.getObjVal? "now"
  let people ← j.getObjValAs? (List String) "people"
  let p := Round.program
  let row ← p.schema.mapM fun field => do
    let cell ← raw.getObjVal? field.name
    let v ← decodeCell field.ty cell |>.mapError fun err => field.name ++ " " ++ err
    if Protocol.render v != cell then throw field.name
    pure (field.name,v)
  let snapshot : Snapshot := ⟨row,[],[],[]⟩
  let read := fun e => Protocol.render <$> eval p.library snapshot [] e
  let items ← people.mapM fun name => do
    let a := Casting.card name
    let role ← read (Deal.current a)
    let flag ← read (Round.ignores a)
    let live ← read (Deal.live.has a)
    pure (name,Json.mkObj [("role",role),("ignore",flag),("live",live)])
  let mut result := [("characters",Json.mkObj items),("areas",Protocol.render Constants.boards)]
  if (← raw.getObjVal? "pc") == .str "整组推理" then
    let group ← read Finale.cOnly
    let discussion ← read History.discussion
    let days ← read (Deal.fieldsOf "推理日期" Finale.chronological .nat)
    let alphabet ← read (Casting.expr "LL.推理字母表")
    result := ("deduction",Json.mkObj [("group",group),("discussion",discussion),
      ("mode",.str "选"),("days",days),("people",alphabet)]) :: result
  return Json.mkObj result

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let reply := match Json.parse line >>= project with
      | .ok data => Json.mkObj [("ok",data)]
      | .error msg => Json.mkObj [("error",.str msg)]
    output.putStrLn reply.compress
    output.flush
