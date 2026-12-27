import Rules.Casting
open Lean Rule

/-- 独立代入只观察制作诊断、制作身份和槽表。输入中无期望。 -/
def inspectCasting (j : Json) : Result Json := do
  let c ← Casting.parse j
  let snap : Snapshot := ⟨c,[],[],[]⟩
  let mut fields := []
  for root in ["F1.A", "F1.C", "F2.f₀", "F2.槽"] do
    let result ← query Casting.schema 0 Casting.library snap root (.b true)
    fields := (root,toJson result) :: fields
  return Json.mkObj fields

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := match Json.parse line >>= inspectCasting with
      | .error msg => Json.mkObj [("error",toJson msg)]
      | .ok data => Json.mkObj [("ok",data)]
    IO.println result.compress
