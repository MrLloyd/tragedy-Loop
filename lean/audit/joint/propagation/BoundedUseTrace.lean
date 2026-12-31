import Protagonist.Protocol
import audit.joint.propagation.ActionMatrix

/-! E788 独立的实录与局部盘逐步取证。前者从正式初态和原始标签重放，
后者只测试声明阈值、实际域和声明后执行，不把替换盘记作可达。 -/
namespace Audit.BoundedUseTrace
open Lean Rule Machine Joint Audit.ActionMatrix

@[export review_value]
def encodeValue (v : V) := (toJson v).compress

def permissions (c : Json) (t : State) : IO Bool := do
  let mut ok := true
  for p in ["0","1","2","joint"] do
    let w ← IO.ofExcept (Protocol.groupedView Round.program t c p (p == "joint") t.log.length)
    let q := (w.setObjVal! "audience" (.str p)).setObjVal! "authorized" (toJson (p == "joint"))
    match ← IO.ofExcept (intake q) with
    | .accepted actual =>
      let ids := if p == "joint" then ["0","1","2"] else [p]
      check (actual.target == view t ids) "入口与授权列不等"
    | .outside | .conflict .. => ok := false
  return ok

def edge (name : String) (cfg : Option Json) (s : State) (n : Normal) (l : Label) : IO State := do
  let t ← IO.ofExcept (step Round.program s l)
  let audited ← match cfg with | none => pure false | some c => permissions c t
  let mut denies := 0
  for ids in [["0"],["1"],["2"],["0","1","2"]] do
    let q := view t ids
    check (Action.cardTest (Action.prepare q s) s n l.values && Action.keep q s n l.values &&
      EffectSupport.keep q s n l.values) s!"{name}/{n.node.point}/{ids} 错删"
    let old := view s ids
    if old != q then
      check (!EffectSupport.keep old s n l.values) s!"{name}/{n.node.point}/{ids} 越界"
      denies := denies+1
  let changed := (t.now.filter fun p => s.now.lookup p.1 != some p.2).map Prod.fst
  IO.println (toJson (name, [audited], n.node.point, Round.program.nodes.idxOf n.node,
    reprStr l.mode,l.values,changed,denies)).compress
  return t

def actual (line : String) : IO Unit := do
  let j ← IO.ofExcept (Json.parse line)
  let name ← IO.ofExcept (j.getObjValAs? String "name")
  let c ← IO.ofExcept (j.getObjVal? "config")
  let mut s ← IO.ofExcept (Flow.beginGame Round.program Round.extra c)
  let labels ← IO.ofExcept (j.getObjValAs? (List Json) "labels")
  for raw in labels do
    let n ← normal s
    let l ← IO.ofExcept (Protocol.parseLabel n raw)
    s ← edge name (some c) s n l

def makeBoard (base : State) (m a : String) (i n : Nat) :=
  let s := board base a i n
  let k := if m == "AHR" then "不安" else "友"
  let b := recipient a
  replace s [("tokens", seq Deal.countT [token a k n,token b "不安" 4,token b "密" 2])]

def declarant (a : String) (l : Label) :=
  match l.values with
  | [.pair (.key _ "友好") (.many _ _ (.key _ b :: _))] => a == b
  | _ => false

def call (base : State) (m a : String) (i n : Nat) (onceOnly : Bool) : IO Unit := do
  let name := s!"{m}/K.{a}/{i}"
  let first := makeBoard base m a i n
  let dom ← normal first
  let some act := if a == "情报商" then dom.labels.find? (declarant a) else some (label a i)
    | throw (IO.userError s!"{name} 无声明")
  check (dom.accepts act && !(← normal (makeBoard base m a i (n-1))).accepts act &&
     !(← normal (once first a i "0" "6")).accepts act &&
     (← normal (once first a i "J" "5")).accepts act == !onceOnly) s!"{name} 声明、阈值或轮限"
  let mut s ← edge name none first dom act
  let mut points := [dom.node.point]
  for _ in [:80] do
    let nd ← normal s
    if nd.node.point == 200 then
      check (!nd.accepts act && points.take 3 == [200,201,202] && points.contains 218)
        s!"{name} 登记或后段 {points}"
      return
    let some l := (nd.page 0 1).head? | throw (IO.userError s!"{name} 无后继 {points}")
    s ← edge name none s nd l
    points := points ++ [nd.node.point]
  throw (IO.userError s!"{name} 未完成 {points}")

def runAll (args : List String) : IO Unit := do
  if args == ["actual"] then
    let rows := (← IO.FS.readFile "audit/joint/propagation/BoundedInputs.jsonl").splitOn "\n"
    for row in rows do
      unless row.isEmpty do actual row
    return
  let .ok (.arr cs) := Json.parse (← IO.FS.readFile "tests/configs.json")
    | throw (IO.userError "缺初态")
  let mut errors := 0
  for c in cs do
    let m ← IO.ofExcept (c.getObjValAs? String "m")
    if args.isEmpty || args.contains m then
      let base ← IO.ofExcept (Flow.beginGame Round.program Round.extra c)
      for (a,i,n,single) in expected do
        try call base m a i n single
        catch e =>
          (← IO.getStderr).putStrLn s!"{m}/K.{a}/{i} {e}"
          errors := errors+1
  check (errors == 0) s!"{errors} 组差异"

end Audit.BoundedUseTrace

def main (args : List String) : IO Unit := Audit.BoundedUseTrace.runAll args
