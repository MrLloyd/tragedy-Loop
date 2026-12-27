import Model
import Adapter
open Lean Forward

abbrev Sessions := Array State
abbrev Reply := Except String (Sessions × Json)

def saveState (ss : Sessions) (s : State) : Sessions × Json :=
  (ss.push s,Json.mkObj [("id",toJson ss.size),("entry",toJson s.log.getLast?)])

def requestLabel (j : Json) : Except String Label := do
  let l : Label ← fromJson? j
  if toJson l != j then throw "标签编码不规范"
  return l

def handle (ss : Sessions) (j : Json) : Reply := do
  let op ← j.getObjValAs? String "op"
  match op with
  | "solitude" =>
    let m ← j.getObjValAs? String "scope"
    let holder ← j.getObjValAs? String "holder"
    let board ← j.getObjValAs? (List (String × String)) "living"
    let r ← forcedKiller m (board.map fun (a,z) => ⟨a,z⟩) holder
    return (ss,toJson (r.map fun q => [q.scope,q.source,q.holder,q.victim]))
  | "compatible" =>
    let moves ← j.getObjValAs? (List (String × String × String)) "moves"
    return (ss,toJson (compatible (moves.map fun (k,a,z) => ⟨k,a,z⟩)))
  | "validate" | "initialize" =>
    let raw ← j.getObjVal? "config"
    let c ← (Wire.decode raw).mapError (Wire.diagnostic · |>.compress)
    if op == "validate" then
      let _ ← (validate c).mapError (Wire.diagnostic · |>.compress)
      return (ss,.bool true)
    let s ← (initializeGame c).mapError (Wire.diagnostic · |>.compress)
    return saveState ss s
  | _ => pure ()
  let id ← j.getObjValAs? Nat "id"
  let some s := ss[id]? | throw "句柄无效"
  match op with
  | "enabled" | "domain" | "page" =>
    let i ← instruction s
    let (mode, group) := match i with
      | .terminal => ("终局",[])
      | .pick g .. | .grid g .. | .power g .. => ("选",g)
      | .auto .. => ("自动",[])
      | .draw .. => ("抽",[])
    if op == "page" then
      let offset ← j.getObjValAs? Nat "offset"
      let size ← j.getObjValAs? Nat "size"
      return (ss,toJson (i.page offset size))
    if op == "domain" then
      if let .grid _ hands positions _ _ := i then
        return (ss,Json.mkObj [("mode",.str mode),("group",toJson group),("discussion",toJson (discussion s)),
          ("hands",toJson hands),("positions",toJson positions)])
    return (ss,Json.mkObj [("mode",.str mode),("group",toJson group),
                           ("discussion",toJson (discussion s)),("labels",toJson i.labels)])
  | "step" =>
    let l ← requestLabel (← j.getObjVal? "label")
    return saveState ss (← step s l)
  | "successors" =>
    let offset ← j.getObjValAs? Nat "offset"
    let size ← j.getObjValAs? Nat "size"
    let children ← successors s offset size
    let (states,items) := children.foldl (fun (acc,out) t =>
      let (states,data) := saveState acc t
      (states,out.push data)) (ss,#[])
    return (states,.arr items)
  | "observe" =>
    let seat ← j.getObjValAs? String "seat"
    let n ← if (j.getObjVal? "length").toOption.isSome then j.getObjValAs? Nat "length" else pure s.log.length
    let some (v,msgs) := observe s seat n | throw "席号或前缀无效"
    return (ss,Json.mkObj [("initial",toJson v),("messages",toJson msgs)])
  | "state" => return (ss,toJson s)
  | "outcome" => return (ss,toJson (outcome s.now))
  | "replay" | "expand" =>
    let items ← j.getObjValAs? (List Json) "labels"
    let mut ls := #[]
    for item in items do
      let l ← (requestLabel item).mapError (fun e => s!"{s.log.length+ls.size} {e}")
      ls := ls.push l
    if op == "expand" then
      match expand s ls.toList with
      | .error (n,e) => throw s!"{n} {e}"
      | .ok r =>
        let (fresh,last) := saveState ss r.state
        return (fresh,Json.mkObj [("result",last),("labels",toJson r.labels)])
    match replay s ls.toList with
    | .error (n,e) => throw s!"{n} {e}"
    | .ok t => return saveState ss t
  | _ => throw "未迁移的操作"

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut ss : Sessions := #[]
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match Json.parse line >>= handle ss with
    | .ok (updated,v) =>
      ss := updated
      output.putStrLn (Json.mkObj [("ok",v)]).compress
    | .error e => output.putStrLn (Json.mkObj [("error",.str e)]).compress
    output.flush
