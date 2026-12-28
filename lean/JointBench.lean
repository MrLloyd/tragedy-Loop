import Protagonist.Propagation
import Protagonist.Search

/-! 只供本地对照。制作、前缀和开关不经过主人公协议。 -/
namespace Bench
open Joint Lean Rule Machine

structure Log where
  assignments : Nat := 0
  checks : Nat := 0
  repeated : Nat := 0
  effectActors : Nat := 0
  edges : Counts := {}
  results : List Json := []
  deriving ToJson

def Log.add (a : Log) (q : Query) (c : Json) (r : Report) : Except String Log := do
  if r.failed then throw "复核失败"
  let b := {a with
    checks := a.checks+1
    edges := a.edges.plus r.counts
    effectActors := a.effectActors + (if r.counts.effects > 0 then 1 else 0)}
  let some h := r.hit | return b
  unless exactView q.target h do throw "命中观察不相符"
  let result := Json.mkObj [("key",toJson (gameKey c)), ("candidate",c)]
  return {b with results := b.results.insert result}

def start (q : Query) (c : Json) : Except String State := do
  let some s ← begin? q c | throw "初见不相符"
  return s

def localSearch (q : Query) (j : Json) (opts : Switches) : Except String Log := do
  let depth ← j.getObjValAs? Nat "depth"
  let configs ← j.getObjValAs? (List Json) "configs"
  let paths ← j.getObjValAs? (List (List Json)) "paths"
  let mut a : Log := {}
  for c in configs do
    for path in paths do
      let s ← start q c
      let root ← path.foldlM (Protocol.takeStep Round.program) s
      a ← a.add q c (search opts q.target root depth)
  return a

def stock := ["主谋","关键人物","杀手","传谣人"]

def assign (c : Json) (roles : List String) : Json :=
  let roster := Key.items (Key.fld c "roster")
  c.setObjVal! "roster" (toJson ((roster.zip roles).map fun (row,r) =>
    row.setObjVal! "role" ((Key.fld row "role").setObjVal! "front" (.str r))))

def slots (q : Query) (j : Json) (enabled : Bool) : Except String Log := do
  let c ← j.getObjVal? "config"
  let locked ← j.getObjValAs? Bool "locked"
  let head := if locked && enabled then ["主谋"] else stock
  let f := Matching.assignments (head :: List.replicate 3 stock) stock enabled
  let mut a : Log := {}
  for i in [:f.size] do
    let some roles := f.get i | continue
    a := {a with assignments := a.assignments+1}
    if !locked || roles.head? == some "主谋" then
      let variant := assign c roles
      a ← a.add q variant (inspectCandidate {} q variant 4)
  return a

def replay (old q : Query) (c : Json) (path : List Json) (cut : Nat)
    (a : Log) : Except String Log := do
  let mut s ← start q c
  let mut work := 0
  for l in path do
    if cut == work && !exactView old.target s then throw "旧命中观察不相符"
    match Protocol.takeStep Round.program s l with
    | .ok t =>
      s := t
      work := work+1
    | .error "非法标签" => break
    | .error e => throw e
  let found := work == path.length && exactView q.target s
  let b := {a with repeated := a.repeated + min work cut}
  b.add q c {hit := if found then some s else none, counts := {steps := work}}

def backflow (q : Query) (j : Json) (enabled : Bool) : Except String Log := do
  let .accepted old ← intake (← j.getObjVal? "old") | throw "旧查询不在范围"
  unless q.extendsOld old do throw "非追加"
  let c ← j.getObjVal? "config"
  let paths ← j.getObjValAs? (List (List Json)) "paths"
  let cut ← j.getObjValAs? Nat "cut"
  let fixed ← j.getObjValAs? Bool "fixed"
  let roster := Key.items (Key.fld c "roster")
  let allow := if enabled then Support.restrictSlots q else allowAll
  let rows := roster.map fun row =>
    let person := ((Key.fld row "name").getStr?).toOption.getD ""
    let front := Key.fld (Key.fld row "role") "front"
    stock.filter fun r => (!fixed || front == .str r) && allow "FS.R3" ["FS.R6"] person r none
  let f := Matching.assignments rows stock true
  let mut a : Log := {}
  for i in [:f.size] do
    let some roles := f.get i | continue
    a := {a with assignments := a.assignments+1}
    for path in paths do
      a ← replay old q (assign c roles) path cut a
  return a

def run (j : Json) (enabled : Bool) : Except String Log := do
  let .accepted q ← intake (← j.getObjVal? "request") | throw "测试查询不在范围"
  match ← j.getObjValAs? String "test" with
  | "slots" => slots q j enabled
  | "sources" => localSearch q j {sources := enabled}
  | "events" => localSearch q j {events := enabled}
  | "backflow" => backflow q j enabled
  | _ => throw "未知对照"

def reasons (j : Json) : Except String Json := do
  let .accepted q ← intake j | throw "观察不在范围"
  let b := Support.inference q
  let names := q.seed.board.map Prod.fst
  let supported := names.filter fun a => Support.restrictSlots q "FS.R3" ["FS.R6"] a "主谋" none
  return Json.mkObj [("gains",toJson (Support.gainsOf q)), ("trail",toJson b.trail.reverse),
    ("domain",toJson b.domain), ("supported",toJson supported)]

end Bench

open Lean

def main (args : List String) : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← (← IO.getStdin).getLine))
  if args == ["reasons"] then
    IO.println (← IO.ofExcept (Bench.reasons j)).compress
    return
  unless args == ["on"] || args == ["off"] do throw (IO.userError "参数应为 on、off 或 reasons")
  let t ← IO.monoNanosNow
  let report ← IO.ofExcept (Bench.run j (args == ["on"]))
  let elapsed := (← IO.monoNanosNow) - t
  IO.println ((toJson report).setObjVal! "nanos" (toJson elapsed)).compress
