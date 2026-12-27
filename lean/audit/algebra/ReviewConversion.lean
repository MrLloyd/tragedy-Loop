import Rules.Round
/-! 仅在核验副本去掉转换，保持配置校验、实参、类型和求值器不变。 -/
namespace ReviewConversion
open Rule Rule.Casting
def deleted : E :=
  let a := v "复制后"
  collect "复制后" baseCards ordT (.pair a.first (get (castFace a) common))
def mutant : Machine.Program :=
  {Round.program with library:=Round.program.library.map fun d =>
    if d.key == "F2.f₀" then {d with body:=deleted} else d}

def check (cfg : Lean.Json) (p : Machine.Program) (converted : Bool) : IO Unit := do
  let s ← IO.ofExcept (Flow.beginGame p Round.extra cfg)
  let some (.just target) := s.now.lookup "extra.t" | throw (IO.userError "缺转换卡")
  let some (.many _ _ entries) := s.now.lookup "roleMap" | throw (IO.userError "无初始身份")
  let name := if converted then "因果残片" else "平民"
  let who := V.pair target ((V.key "身份" name).pair (.null roleT))
  unless entries.contains who do throw (IO.userError ("初态不含 "++name))
  let probe := fun (e : E) => IO.ofExcept (eval p.library (Machine.snapshot s) [] e)
  let .many _ _ reset ← probe (expr "G5.重装") | throw (IO.userError "无复原身份")
  unless reset.contains who do throw (IO.userError ("复原不含 "++name))
  let v := V.many .seq cardT [target]
  let now ← probe (expr "G5.复原")
  let prev := overwrite (overwrite (overwrite s.now "loop" (.n 2)) "prevLoc" now) "loc" now
  let q := {s with now := overwrite (overwrite prev "hasPrev" (.b true)) "prevDead" v}
  let gift ← IO.ofExcept (eval p.library (Machine.snapshot q) [] (expr "G6.授予"))
  unless gift == V.pair (.b false) (.b converted) do throw (IO.userError ("授予 "++reprStr gift))
  for guess in ["平民","因果残片"] do
    let answer := (target.pair (.key "文本" "单")).pair (.key "身份" guess)
    let result ← probe (.call "G9.判定" (.lit answer))
    unless result == .b (converted || guess == "平民") do throw (IO.userError ("答题 "++guess))

def run : IO Unit := do
  let .ok (.arr rows) := Lean.Json.parse (← IO.FS.readFile "tests/configs.json")
    | throw (IO.userError "制作样例")
  let some cfg := rows.find? (fun j => (j.getObjValAs? String "m").toOption == some "BTX+")
    | throw (IO.userError "缺 BTX+")
  check cfg Round.program true
  check cfg mutant false
  IO.println "删除实装转换而保留其余 296 式，初态、复原、上轮死者授牌和因果残片答题全部辨出首差"
end ReviewConversion
def main := ReviewConversion.run
