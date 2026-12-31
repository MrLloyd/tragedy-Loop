import Protagonist.Protocol

/-! 对正式制作的正反例核验作用于真实 U 票的早退。
    票内原串由验收给定。合法初见取自另一个有同头的独立实局。 -/
namespace Audit.ReviewConstruction
open Lean Joint Rule

@[export review_value]
def reviewValue (v : V) := (toJson v).compress

def verify (line : Json) : Except String Json := do
  let c := Key.fld line "candidate"
  let cfg := Key.fld line "header"
  let name ← line.getObjValAs? String "name"
  let expected ← line.getObjValAs? Bool "legal"
  let same ← line.getObjValAs? Bool "same"
  let w := c.compress
  let parsed ← Json.parse w
  let fields ← Casting.decode parsed
  let actual := Casting.parse parsed
  unless actual.isOk == expected do throw s!"{name} 正式制作结论不同"
  let fs := CastFilter.tests (SlotValid.view fields)
  let failed := (fs.filter (fun x => !x.2)).map Prod.fst
  unless expected == failed.isEmpty do throw s!"{name} F2 输入漏检"
  let enough := RawSupport.slots fields
  let root ← Flow.beginGame Round.program Round.extra cfg
  let mut results := []
  for a in ["0","1","2","joint"] do
    let wire ← Protocol.groupedView Round.program root cfg a (a == "joint") 0
    let views ← wire.getObjValAs? (List Json) "views"
    let seats ← seatsFor a (a == "joint")
    let cols := (seats.zip views).map fun (id,v) => v.setObjVal! "seat" (.str id)
    let j := ((wire.setObjVal! "audience" (.str a)).setObjVal! "authorized"
      (toJson (a == "joint"))).setObjVal! "views" (toJson cols)
    let .accepted q ← intake j | throw s!"{name} 授权初见未受理"
    unless FirstSupport.keep q fields == same do throw s!"{name} 初见不是预期对照"
    let s ← installGrant j (← Session.start q 1 [])
    let t ← s.visit ⟨w,false,0,Session.originalAddress 2⟩
    if expected then
      unless same && enough && !t.ruledOut w && t.table.entries.length == 1 &&
        t.saved.any (fun x => x.writing == w && exactView q.target x.state) do
        throw s!"{name} {a} 合法开局误删"
    else
      unless t.ruledOut w && t.table.entries.isEmpty && t.table.decks.isEmpty && t.saved.isEmpty do
        throw s!"{name} {a} 没有在完整核验前拒绝"
    results := (a,t.ruledOut w,t.table.entries.length,t.saved.length)::results
  return Json.mkObj [("name",.str name),("same",toJson same),("slots",toJson enough),
    ("legal",toJson expected),("failed",toJson failed),("outcomes",toJson results.reverse)]

def checkInput : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let row ← IO.ofExcept (Json.parse line >>= verify)
    IO.println row.compress
    (← IO.getStdout).flush

end Audit.ReviewConstruction
