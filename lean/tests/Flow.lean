import Rules.Protocol
open Lean Rule Rule.Machine

def readOK : Rule.Result α → IO α
  | .ok v => pure v
  | .error e => throw (IO.userError e)

def main : IO Unit := do
  let p := Flow.assemble [] [] [] []
  let j ← readOK <| Json.parse (← IO.FS.readFile "tests/configs.json")
  for c in ← readOK j.getArr? do
    let m ← readOK (c.getObjValAs? String "m")
    let s ← readOK (Flow.beginGame p [] c)
    let [l,r,_,_] := (← IO.FS.readFile (if m == "LL" then "tests/LL.jsonl" else "tests/FS.jsonl")).trim.splitOn "\n"
      | throw (IO.userError "用例")
    let _ ← readOK (Json.parse l)
    let raw ← readOK (Json.parse r)
    let ls ← readOK (raw.getObjValAs? (List Json) "labels")
    let mut t := s
    for x in ls do
      let y := if m == "AHR" then ((x.compress.replace "单" "表")) else x.compress
      t ← readOK (Protocol.takeStep p t (← readOK (Json.parse y)))
    let labels := t.log.map Event.label
    let u ← readOK (replay p s labels)
    unless t == u do throw (IO.userError "重放")
    let views ← ["J","0","1","2"].mapM fun i => readOK (Protocol.view p t c i t.log.length)
    IO.println (Json.mkObj [("m",.str m),("views",toJson views),("winner",toJson (outcome t))]).compress
