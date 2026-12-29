import Protagonist.Protocol

namespace Audit.EdgeReview
open Joint Lean

theorem version_source {m : Memory} {j : Json} {s : Session}
    (ok : versioned m j = .ok s) :
    m = some s ∧ j.getObjValAs? Nat "version" = .ok s.version := by
  cases m with
  | none => contradiction
  | some t =>
    simp only [versioned, Bind.bind, Except.bind] at ok
    cases h : j.getObjValAs? Nat "version" with
    | error => simp [h] at ok
    | ok n =>
      by_cases eq : n = t.version
      · subst n
        simp [h,pure,Except.pure] at ok
        subst s
        exact ⟨rfl,rfl⟩
      · simp [h,eq] at ok

theorem blocked_no_work (q : Query) (v n : Nat) (why : String) :
    ((Session.blocked q v why).run n).map Prod.fst = .ok (Session.blocked q v why) := rfl

theorem frame_inverse (a : StepReuse.Address) (i j n m : Nat)
    (h : StepReuse.Traversal.atSlot a "follow" i n i =
         StepReuse.Traversal.atSlot a "follow" j m j) : i = j ∧ n = m := by
  have e := congrArg StepReuse.Address.path h
  simp [StepReuse.Traversal.atSlot] at e
  exact ⟨e.1,e.2.1⟩

#print axioms version_source
#print axioms blocked_no_work
#print axioms frame_inverse

def check (b : Bool) (why : String) : IO Unit := do
  unless b do throw (IO.userError why)

def send (m : Memory) (j : Json) (status := "partial") : IO Session := do
  let (some s,r) := request m j.compress | throw (IO.userError "会话丢失")
  check (Key.fld r "status" == .str status) s!"预期 {status}，得到 {Key.fld r "status"}"
  if Key.fld j "mode" == .str "temporary" then
    check (Key.fld r "version" == .null && Key.fld r "temporary" == .bool true) "临查标记"
  return s

def more (v n : Nat) := Json.mkObj [("op",.str "more"),("version",toJson v),("work",toJson n)]

def trace (s : Session) :=
  s.table.trial.newest.map fun e => (e.1,e.2.address,e.2.miss)

-- 只读实际返回的票，逐键检查首次及重访，不调用原计算。
def count (name : String) (s : Session) (skip := 0) : IO Unit := do
  let mut seen : Std.HashSet StepReuse.Key := {}
  let mut addresses : List StepReuse.Address := []
  let mut req := 0
  let mut misses := 0
  let mut norms := 0
  for (k,a,b) in (trace s).reverse do
    check (!addresses.contains a && b != seen.contains k) s!"{name} 重址或未中标记错误"
    if addresses.length ≥ skip then
      req := req + 1
      if b then misses := misses + 1
      if let .norm .. := k then norms := norms + 1
    addresses := a :: addresses
    seen := seen.insert k
  check (seen.size == s.table.trial.delta.size) "表项数"
  IO.println s!"{name} 请求 {req}（正规化 {norms}，执行 {req-norms}），未中 {misses}，复用 {req-misses}，累计命中史 {s.saved.length}"

def review : IO Unit := do
  let line := (← IO.FS.readFile "audit/joint/example.jsonl").splitOn "\n" |>.head!
  let j ← IO.ofExcept (Json.parse line)
  let p ← send none j
  let [x] := p.saved | throw (IO.userError "样本缺首中")
  count "P" p
  let f ← send (some p) (more 1 1)
  count "F" f (trace p).length
  -- 与隔离 C 计数逐次比较。大写表示对应的正式调用确实应当发生。
  let events := (trace f).reverse.map fun (k,_,b) =>
    match k with
    | .norm .. => if b then "nN" else "n"
    | .exec .. => if b then "eE" else "e"
  IO.println ("PF=" ++ String.join events)
  let u ← send (some f) (more 1 1)
  check (u.turn == 3 && trace u == trace f && u.table.entries.any (·.writing == "")) "空串"
  let app := (j.setObjVal! "op" (.str "append")).setObjVal! "version" (toJson 1)
  let tmp := (app.setObjVal! "mode" (.str "temporary")).setObjVal! "authorized" (.bool true)
  let back ← send (some u) tmp
  check (trace back == trace u && back.version == 1) "临查污染"
  let a ← send (some back) app
  let control ← send (some u) app
  check (a.version == 2 && a.table.grant.map Subtype.val == some false &&
    trace a == trace control && a.saved.map Hit.path == control.saved.map Hit.path) "同号异许可"
  count "A" a
  let fresh ← send (some a) (j.setObjVal! "authorized" (.bool true))
  check (fresh.version == 3 && fresh.table.grant.map Subtype.val == some true &&
    trace fresh == trace p) "重开未清表"
  let v := (Key.items (Key.fld j "views")).head!
  let ms := Key.items (Key.fld v "messages")
  let v' := v.setObjVal! "messages" (toJson (ms ++ [toJson (("暗置",["甲","乙","丙"]) : Msg)]))
  let recReq := (app.setObjVal! "views" (toJson [v'])).setObjVal! "mode" (.str "auto")
  let logged ← send (some p) recReq "recorded"
  let denied ← send (some logged) app "invalid"
  let resumed ← send (some denied) (more 1 1)
  check (resumed.recorded.isSome && trace resumed == trace f) "录制后拒绝或续算"
  -- 从此处开始注入内部队列，不能按自然协议到达性解读。
  let seed := {p with prior := [x,x]}
  let first ← send (some seed) (more 1 1)
  let second ← send (some first) (more 1 1)
  let extra := (trace second).take ((trace second).length - (trace first).length)
  check (!extra.isEmpty && extra.all (fun (_,addr,b) =>
    !b && addr.source == .prior && addr.position == 1) &&
    second.saved.length == 2 * first.saved.length - p.saved.length &&
    second.turn == p.turn && second.table.consumed == 2) "重复旧项"
  count "重复 A[1]" second (trace first).length
  let frame : Rule.Control.Frame := ⟨"",[]⟩
  let bad := {x with state := {x.state with pc := .live (.resume frame frame) []}}
  let broken := {p with prior := [x,bad]}
  let failed ← send (some broken) (more 1 2) "failed"
  let retried ← send (some failed) (more 1 1)
  check (trace failed == trace p && trace retried == trace first &&
    retried.prior.length == 1 && retried.saved.map Hit.path == first.saved.map Hit.path) "回滚重试"
  let raw := fun d => (StepReuse.Traversal.full x.writing x.state d p.table.trial (.raw 23)).val
  for d in [0,1,2] do
    let got := (raw d).value
    let ref := forest false p.plan.q.target x.state d
    check (got.states == ref.states && got.states.head? == some x.state &&
      got.steps == ref.steps && got.cuts == ref.cuts && got.failed == ref.failed) "原域深度"
  let altered := {x.state with log := x.state.log.reverse}
  let t := (raw 1).trial
  check (altered != x.state && (StepReuse.lookup t (.norm x.writing x.state)).isSome &&
    (StepReuse.lookup t (.norm x.writing altered)).isNone) "同长度异日志"
  IO.println "同号异许可、重开、录制、重复地址、回滚重试、原域深度及异日志通过"

end Audit.EdgeReview

def main : IO Unit := Audit.EdgeReview.review
