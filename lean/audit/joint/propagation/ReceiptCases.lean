import Protagonist.Protocol

/-! 只交授权列与组给 intake。固定同一原位，对照未合取组序条件的制作关系。 -/
namespace Audit.ReceiptCases
open Lean Joint

def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

def query (j : Json) : IO Query := do
  let .accepted q ← IO.ofExcept (intake j) | throw (IO.userError "未受理")
  return q

def load (lines : Array String) (line atCheck : Nat) (name : String) : IO Json := do
  let row ← IO.ofExcept (Json.parse lines[line-1]!)
  check ((← IO.ofExcept (row.getObjValAs? String "name")) == name) "原史变化"
  let checks ← IO.ofExcept (row.getObjValAs? (Array Json) "checks")
  IO.ofExcept (checks[atCheck]!.getObjVal? "query")

def before (q : Query) (s : Session) (i : Nat) :=
  CastStage.select (CastStage.keep s.plan.seed 0 (Session.observations q) (FirstSupport.keep q))
    (s.plan.panels 0) i

def position (s : Session) : IO (Nat × Json) := do
  for i in [:128] do
    if let some (some cfg) := before s.plan.q s i then return (i,cfg)
  throw (IO.userError "前 128 位没有制作票")

def verify (s : Session) (i : Nat) (cfg j : Json) (groups : List (List Nat)) (ok : Bool) : IO Unit := do
  let q ← query (j.setObjVal! "choiceGroups" (toJson groups))
  check (q.target.map View.msgs == s.plan.q.target.map View.msgs) "意外改变授权消息"
  check (Receipt.keep q.target == ok) "组序预期不同"
  check (before q s i == some (some cfg) && s.initial.get i == some cfg) "原位或旧守卫不同"
  check (Session.selectCandidate q s.origin 0 i == some (if ok then some cfg else none))
    "现行制作筛查未接入"
  check ((Session.selectCandidate q s.origin 0 s.initial.size).isNone) "外空洞被暂缓"
  for turn in [3*i,3*(i*(i+1)/2+i)+1] do
    let addr := Session.originalAddress turn
    match Session.pickSlot q ⟨s.origin,turn⟩ addr with
    | .empty => throw (IO.userError "原位丢失")
    | .defer x =>
      check (!ok && x.page.turn == turn && x.page.origin.version == s.version) "未保持原页"
    | .ticket k =>
      check (ok && k.fast && k.w == cfg.compress && k.depth == q.budget 0 &&
        decide (k.address = addr)) "错误的票"
  IO.println s!"{q.header.m} 位{i} 组{groups} H/F保留={ok} 外空洞保持"

def run : IO Unit := do
  let lines := (← IO.FS.readFile "audit/joint/propagation/BoundedInputs.jsonl").splitOn "\n" |>.toArray
  let fs ← load lines 2 2 "FS-候场"
  let f ← query fs
  let gs ← IO.ofExcept (fs.getObjValAs? (List (List Nat)) "choiceGroups")
  check (gs == [[1,0,0],[0,1,0]] && f.target.flatMap Receipt.pairs == [(0,17),(1,32)])
    "FS 回执盘面数"
  let s ← IO.ofExcept (Session.start f 1 [])
  let (i,c) ← position s
  verify s i c fs gs true
  verify s i c fs gs.reverse false
  verify s i c fs [[1,1,0]] false
  let mz ← load lines 15 0 "07-MZ-2"
  let m ← query mz
  let hs ← IO.ofExcept (mz.getObjValAs? (List (List Nat)) "choiceGroups")
  check (hs == gs ++ [[0,0,1],[0,0,2]] &&
    Receipt.pairs m.target[2]! == [(2,45),(3,45),(3,45)]) "MZ 同盘面多回执"
  let t ← IO.ofExcept (Session.start m 1 [])
  let (k,d) ← position t
  verify t k d mz hs true
  verify t k d mz (gs ++ [[0,0,3]]) true

end Audit.ReceiptCases

def main : IO Unit := Audit.ReceiptCases.run
