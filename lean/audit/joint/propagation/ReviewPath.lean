import Protagonist.Protocol

/-! 独立从正式初态和原始 step 取真实轨迹。本文件不读取传播审计中的预期值。
    授权观察用 groupedView 逐席抽取。逐边核对实际前缀及追加后的版本。 -/
namespace Audit.ReviewPath
open Lean Rule Rule.Machine Joint

def check (h : Bool) (reason : String) : Except String Unit := do
  unless h do throw reason

def field (j : Json) (k : String) : Except String String := j.getObjValAs? String k

structure Sample where
  cfg : Json
  plan : Structure
  roster : CastStage.Given
  calendar : Make.Calendar
  extra : Json

def sample (j : Json) : Except String Sample := do
  let m ← field j "m"
  let extra ← j.getObjVal? "extra"
  let p ← Make.loadSlots m {
    y := ← field j "y"
    x := ← j.getObjValAs? (List String) "x"
    b := (extra.getObjValAs? Nat "b").toOption
    y2 := (field extra "y2").toOption
    added := (field extra "added").toOption }
  let cards ← (← j.getObjValAs? (List Json) "roster").mapM fun c => do
    let actor ← field c "name"
    let role ← c.getObjVal? "role"
    let a ← field role "front"
    let b := (field role "back").toOption
    let sources ← c.getObjValAs? (List (String × Nat)) "sources"
    return (actor,Slot.mk a b sources)
  let days ← (← j.getObjValAs? (List Json) "calendar").mapM fun d => do
    return (← d.getObjValAs? Nat "day",← field d "title",← field d "note",
      ← field d "event",← field d "actor")
  return ⟨j,p,cards,days,extra⟩

def query? (c : Json) (s : State) (a : String) : Except String (Option Query) := do
  let wire ← Protocol.groupedView Round.program s c a (a == "joint") s.log.length
  let q := (wire.setObjVal! "audience" (.str a)).setObjVal! "authorized" (toJson (a == "joint"))
  match ← intake q with
  | .outside => return none
  | .conflict _ reason => throw s!"实录误判矛盾 {reason}"
  | .accepted x =>
    check (exactView x.target s) "整列实录不相等"
    return some x

def cast (x : Sample) (q : Query) (tag : String) : Except String Unit := do
  let names := x.roster.map Prod.fst
  let test := Session.observations q x.plan names
  check (test [] none none) s!"{tag} 空分配"
  check (test [] (some x.calendar) none) s!"{tag} 原日历"
  for i in [:x.roster.length+1] do
    check (test (x.roster.take i) (some x.calendar) (some x.extra)) s!"{tag} 前 {i} 张"
    check (test (x.roster.reverse.take i) (some x.calendar) (some x.extra)) s!"{tag} 反向 {i} 张"

structure Counts where
  edges : Nat := 0
  tests : Nat := 0
  cuts : Nat := 0
  silent : Nat := 0
  denied : Nat := 0
  preamble : Nat := 0
  points : List Nat := []
  deriving ToJson

def run (q : Sample) : Except String Counts := do
  let mut s ← Flow.beginGame Round.program Round.extra q.cfg
  let mut count : Counts := {}
  let mut ended := false
  for i in [:145] do
    let some n ← normalize Round.program s | ended := true; break
    let l::_ := n.page 0 1 | throw "正式可达位置无首行"
    let t ← step Round.program s l
    let mark := s!"{i+1}/{n.node.key}"
    let mut outside := false
    for a in ["0","1","2","joint"] do
      let some actual ← query? q.cfg t a | outside := true; break
      let h := actual.target
      let tag := mark ++ "/" ++ a
      check (Action.cardTest (Action.prepare h s) s n l.values) s!"{tag} A 错删"
      check (Action.keep h s n l.values) s!"{tag} A 公式错删"
      check (EffectSupport.keep h s n l.values) s!"{tag} E/T 错删"
      let silence := exactView h s
      if !silence && count.edges > 0 then
        let some prior ← query? q.cfg s a | throw s!"{tag} 前父越界"
        check (!EffectSupport.keep prior.target s n l.values)
          s!"{tag} 旧目标未排除越界发布"
        count := {count with denied := count.denied+1}
      if !silence && (!q.roster.isEmpty && (n.node.point ≥ 70 || i % 5 == 0)) then
        cast q actual tag
        count := {count with cuts := count.cuts+1}
      count := {count with tests := count.tests+1, silent := count.silent+silence.toNat}
    if outside then
      if count.edges > 0 then ended := true; break
      count := {count with preamble := count.preamble+1}
    else
      count := {count with edges := count.edges+1,points := (count.points ++ [n.node.point]).eraseDups}
    s := t
  check ended "达到审查限额前仍未离开查询域"
  check (count.edges ≥ 13 && count.denied > 0 && count.silent > 0 && count.cuts > 0)
    s!"有效边及时间读点不足 {toJson count}"
  return count

end Audit.ReviewPath

def main (args : List String) : IO Unit := do
  let .ok (.arr cs) := Lean.Json.parse (← IO.FS.readFile "tests/configs.json") |
    throw (IO.userError "资料格式")
  let mut bad := 0
  for c in cs do
    let m ← IO.ofExcept <| c.getObjValAs? String "m"
    if args.isEmpty || args.contains m then
      let x ← IO.ofExcept (Audit.ReviewPath.sample c)
      match Audit.ReviewPath.run x with
      | .ok counts => IO.println <| (Lean.Json.mkObj [("module",.str m),("ok",Lean.toJson counts)]).compress
      | .error e =>
        IO.println <| (Lean.Json.mkObj [("module",.str m),("error",.str e)]).compress
        bad := bad + 1
      (← IO.getStdout).flush
  if bad != 0 then throw (IO.userError s!"{bad} 组差异")
