import Protagonist.Input

/-! 从合法制作和原标签重取授权观察，逐席消息相同时独立验证组串。 -/
namespace ChoiceGroups
open Lean Rule Rule.Machine Joint

def check (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def loadCase (rows : Array String) (line : Nat) : IO (Json × State) := do
  let setup ← IO.ofExcept (Json.parse rows[line-1]!)
  let config ← IO.ofExcept (setup.getObjVal? "config")
  let run ← IO.ofExcept (Json.parse rows[line]!)
  let labels ← IO.ofExcept (run.getObjValAs? (List Json) "labels")
  let mut s ← IO.ofExcept (Flow.beginGame Round.program Round.extra config)
  for label in labels do
    s ← IO.ofExcept (Rule.Protocol.takeStep Round.program s label)
  return (config,s)

def readQuery (c : Json) (s : State) (n : Nat) (a : String) : IO Query := do
  let j ← IO.ofExcept (Rule.Protocol.groupedView Round.program s c a (a == "joint") n)
  let .accepted q ← IO.ofExcept (intake ((j.setObjVal! "audience" (.str a)).setObjVal!
    "authorized" (toJson (a == "joint")))) | throw (IO.userError "未接收授权记录")
  return q

def pairCase (rows : Array String) (line cut : Nat) (one : String)
    (prior later : List (List Nat)) : IO Unit := do
  let (c,u) ← loadCase rows line
  let (d,v) ← loadCase rows (line + 14)
  let a ← readQuery c u u.log.length "joint"
  let b ← readQuery d v v.log.length "joint"
  let old ← readQuery c u cut "joint"
  let x := groupsOf a.target u
  let y := groupsOf b.target v
  check (x == (groupsOf old.target {u with log := u.log.take (cut-1)}) ++ prior &&
    y == x.dropLast.dropLast ++ later) "分组或重数错误"
  check (a.target.map Joint.View.msgs == b.target.map Joint.View.msgs) "夹具消息不同"
  check (a.extendsOld old && !b.extendsOld old) "追加允许更改旧组"
  check (exactView a.target u && exactView b.target v &&
    !fits a.target v && !fits b.target u) "逐列相同但未检验选择组"
  for i in ["0","1","2"] do
    let single ← readQuery c u u.log.length i
    check (exactView single.target u && exactView single.target v == (i != one)) "单席权限"
  check (!(Rule.Protocol.groupedView Round.program u c "joint" false cut).isOk)
    "缺少授权仍可读三席"

def run : IO Unit := do
  let rows := (← IO.FS.readFile "audit/joint/choice-events.jsonl").splitOn "\n" |>.toArray
  for bad in [[],[[0],[2]],[[1]],[[2,0]]] do
    check (!(readGroups (Json.mkObj [("choiceGroups",toJson bad)]) [2]).isOk) "分组格式"
  check (!(readGroups (Json.mkObj []) [2]).isOk) "遗漏同席组界"
  check (!(readGroups (Json.mkObj []) [1,1,0]).isOk) "遗漏联合组界"
  pairCase rows 1 134 "2" [[0,0,1],[0,0,1]] [[0,0,2]]
  IO.println "MZ 同席组界、追加与命中通过"
  pairCase rows 85 140 "" [[1,0,0],[0,1,0]] [[1,1,0]]
  IO.println "LL 跨席组界、授权与单席删零通过"

end ChoiceGroups

def main : IO Unit := ChoiceGroups.run
