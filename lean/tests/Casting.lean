import Rules.Casting
open Rule Lean
namespace CastingTest

def inspect (r : Row) (root : String) : IO V := do
  IO.ofExcept (query Casting.schema 0 Casting.library ⟨r,[],[],[]⟩ root (.b true))

def expect (j : Json) (err : Option String := none) : IO Unit := do
  match err, Casting.parse j with
  | none, .ok _ => return
  | some e, .error msg => if e == msg then return else throw (IO.userError s!"预期 {e}，实际 {msg}")
  | none, .error msg => throw (IO.userError (msg ++ " " ++ j.compress))
  | some e, .ok _ => throw (IO.userError s!"未拒绝 {e}")

def set (j : Json) (k : String) (x : Json) : Json :=
  match j with | .obj t => .obj (t.insert compare k x) | _ => j

def erase (j : Json) (k : String) : Json :=
  match j with | .obj t => .obj (t.erase compare k) | _ => j

def matrix : IO Unit := do
  IO.ofExcept Casting.book.audit
  IO.println s!"制作表达 {Casting.library.length} 个，静态检查通过"
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "缺制作")
  let mut seen := []
  for j in rows do
    let m ← IO.ofExcept (j.getObjValAs? String "m")
    seen := m :: seen
    let r ← IO.ofExcept (Casting.parse j)
    let .many .seq _ slots ← inspect r "F2.槽" | throw (IO.userError "无槽表")
    let .many .seq _ roster ← inspect r "F2.f₀" | throw (IO.userError "无制作身份")
    IO.println s!"{m} 槽 {slots.length} 名单 {roster.length}"
    for d in [none,some (0:Nat),some 1,some 2] do
      let j' := (d.map fun val => set j "d" (toJson val)).getD (erase j "d")
      let error := if m == "LL" then (if d.isSome then some "冲突 F9" else none)
        else if d.isNone then some "缺输入 d" else if d == some 2 then some "冲突 F9" else none
      expect j' error
    expect (set j "d" .null) (some (if m == "LL" then "冲突 F9" else "缺输入 d"))
    expect (set j "loops" (toJson (2^100 : Nat)))
    expect (set j "days" (toJson (2^100 : Nat)))
    expect (set j "loops" (toJson (0 : Nat))) (some "冲突 轮日")
    expect (set j "seats" (toJson (3 : Nat))) (some "范围外")
    expect (set j "x" (.arr #[])) (some "冲突 Y/X")
    let .error "规则未定 证据" := (Casting.diagnose r (some "证据")).bind Casting.renderProblem
      | throw (IO.userError "缺少未定诊断")
  unless seen.length == 9 && seen.eraseDups.length == 9 do throw (IO.userError "模组不全")
  IO.println "九配置开关、冲突、缺值、范围外、未定诊断与大整数通过"

end CastingTest

def main := CastingTest.matrix
