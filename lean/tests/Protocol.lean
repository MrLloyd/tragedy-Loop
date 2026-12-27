import Rules.Round
import Rules.Driver
open Lean Rule Rule.Machine Rule.Round Rule.Protocol

/-- 独立以规范标签构造路径。每一步直接执行 Machine.step。 -/
def direct (c : Json) (ls : List Wire) : Rule.Result Json := do
  let mut s ← Flow.beginGame program extra c
  for w in ls do
    let n ← Driver.requireNormal program s
    let l ← parseLabel n (toJson w)
    s ← step program s l
  let req := Json.mkObj [("op",.str "state"),("id",toJson 0)]
  let (_,obj) ← Driver.handle program extra policy #[⟨c,s,(ls.map toJson).toArray⟩] req
  return obj

def main : IO Unit := do
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "JSON")
  for j in rows do
    let .ok m := j.getObjValAs? String "m" | throw (IO.userError "输入")
    let heroes := ["0","1","2"]
    let start := [Wire.pick heroes (.leader 0),.auto]
    let ls := start ++ (if m == "LL" then [.draw "ABC"] else
      [.pick heroes (.vote true),.auto,.pick heroes (.answer ("医生",if m == "AHR" then "表" else "单") "平民"),.auto])
    match direct j ls with
    | .ok t => IO.println t.compress
    | .error e => throw (IO.userError e)

