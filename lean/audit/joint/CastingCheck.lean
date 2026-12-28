import Protagonist.Casting
open Joint Lean

namespace Audit

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw <| IO.userError message

def toSeed (j : Json) : Except String Seed := do
  let cs ← j.getObjValAs? (List Json) "roster"
  let ds ← j.getObjValAs? (List Json) "calendar"
  let board ← cs.mapM fun c => do
    return (← c.getObjValAs? String "name",← c.getObjValAs? String "origin")
  let dates ← ds.mapM fun d => do
    return (← d.getObjValAs? Nat "day",← d.getObjValAs? String "title",← d.getObjValAs? String "note")
  return ⟨← j.getObjValAs? _ "m",← j.getObjValAs? _ "talk",← j.getObjValAs? _ "loops",
    ← j.getObjValAs? _ "days",(j.getObjValAs? Nat "d").toOption,dates,board⟩

def first (s : Seed) : IO Unit := do
  let t ← IO.monoMsNow
  let ps ← IO.ofExcept (prepare s)
  let t1 ← IO.monoMsNow
  let f := assemble s ps 4 allowAll
  let t2 ← IO.monoMsNow
  for i in [:min f.size 4096] do
    if let some j := f.get i then
      if (Rule.Casting.parse j).isOk then
        let endTime ← IO.monoMsNow
        IO.println s!"{s.m} 结构={ps.length} 首个合法项={i} 构造={t1-t}/{t2-t1}ms 校验={endTime - t2}ms"
        return
  throw <| IO.userError s!"{s.m} 未命中"

end Audit

def main (args : List String) : IO Unit := do
  let cs ← IO.ofExcept ((Json.parse (← IO.FS.readFile "tests/configs.json")).bind Json.getArr?)
  for j in cs do
    let s ← IO.ofExcept (Audit.toSeed j)
    if args.isEmpty || args.contains s.m then Audit.first s
