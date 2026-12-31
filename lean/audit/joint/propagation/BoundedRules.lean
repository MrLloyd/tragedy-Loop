import Protagonist.Protocol
import audit.joint.propagation.BoundedHistory

/-! 复用逐规则验收的授权目标及旧断言，另以原始边核对 Session.visit。
    只在已失配的消息列或组列后停止原始展开，符合前缀而无解的支仍穷举。 -/
namespace Audit.BoundedRules
open Lean Rule Machine Joint Audit.Bounded

def reference (g : Goal) (root : State) (depth : Nat) : IO Raw := do
  let mut level := [root]
  let mut all := [root]
  for _ in [:depth] do
    let mut next := []
    for p in level do
      let rows ← IO.ofExcept (enabled Round.program p)
      for l in rows.eraseDups do
        let t ← IO.ofExcept (step Round.program p l)
        next := t :: next
    all := next ++ all
    level := next.filter (compatible g)
  return ⟨root,root.log.length + depth,all⟩

def cutting (r : State) (endState : State) (n : Nat) : IO State := do
  if n == 0 then return r
  let some e := endState.log[n-1]? | throw (IO.userError "切点")
  return ⟨e.after,e.next,endState.log.take n⟩

def before (s t : State) := s.log.length < t.log.length && starts s.log t.log

/-- 对本组被延后的相容前缀，另从该节点仅沿原始单值域走到失配。
    即使走出对照窗口也不能把未遇停点本身当作排除。 -/
def conflict (g : Goal) (p : State) : IO Unit := do
  let mut s := p
  for _ in [:80] do
    check (!complete g s) "暂缓前缀含合法停点"
    match ← IO.ofExcept (enabled Round.program s) with
    | [] =>
      let .ok none := normalize Round.program s | throw (IO.userError "不能认定终局")
      return ()
    | [l] =>
      s ← IO.ofExcept (step Round.program s l)
      if !compatible g s then return ()
    | _ => throw (IO.userError "暂缓位在失配前仍有其他选择")
  throw (IO.userError "未能用确定段证实暂缓")

def inspectWindow (tag w : String) (g : Goal) (r : Raw) (q : Session) (fast : Bool) :
    IO (Nat × Nat × Nat) := do
  let some deck := q.table.decks.lookup w | throw (IO.userError s!"{tag} 前沿缺失")
  let stops := r.states.filter (complete g)
  let expected := stops.filter fun t => !fast || !(stops.any fun u => before u t)
  let got := deck.ordered
  let hits := q.saved.filter (·.writing == w)
  check (!deck.failed && got.eraseDups == got) s!"{tag} 前沿失败或重复"
  diff (tag ++ " 逐停点") expected (hits.map Hit.state)
  diff (tag ++ " 长度") (expected.map (·.log.length)) (hits.map (·.state.log.length))
  diff (tag ++ " 全部命中格") expected (got.filter (complete g))
  let c ← IO.ofExcept (Json.parse w)
  diff (tag ++ " 键") (expected.map fun _ => refKey c) (hits.map Hit.key)
  let todo ← pending tag r deck got
  for u in got do
    check (r.states.contains u && (u == r.root || compatible g u)) s!"{tag} 多出非原始相容前缀"
  let mut wait := 0
  for p in r.states do
    if !got.contains p then
      let ancestor := got.filter (fun u => before u p)
      check (!ancestor.isEmpty) s!"{tag} 根或祖先丢失"
      let some u := ancestor.mergeSort (fun x y => x.log.length ≥ y.log.length) |>.head?
        | throw (IO.userError "缺祖先")
      let some leaf := deck.todo.find? (·.state == u) | throw (IO.userError s!"{tag} 无可恢复祖先")
      let some e := p.log[u.log.length]? | throw (IO.userError "缺原始首边")
      check (!((leaf.rest.map Prod.snd).getD []).contains e.label) s!"{tag} 未访记为已访"
      if compatible g p && (!fast || !stops.any (fun v => before v p)) then
        check (!stops.any (fun v => starts p.log v.log)) s!"{tag} 暂缓支内有目标停点"
        let some n ← IO.ofExcept (normalize Round.program u) | throw (IO.userError "漏掉原始正规形")
        let h := q.plan.q.target
        check ((Action.rows h u n []).contains e.label.values &&
          EffectSupport.keep h u n e.label.values && !Interval.keep h u n e.label.values)
          s!"{tag} 未访相容首行未定位到确定段"
        conflict g p
        wait := wait + 1
  return (expected.length,todo,wait)

def trial (name : String) (c : Json) (root finalState : State) (spec : Json) : IO Unit := do
  let j := atKey spec "query"
  let a ← IO.ofExcept (j.getObjValAs? String "audience")
  let cols := ((seats a).zip (arrayList (atKey j "views"))).map fun (i,v) => v.setObjVal! "seat" (.str i)
  let req := j.setObjVal! "views" (toJson cols)
  let start ← IO.ofExcept (spec.getObjValAs? Nat "start")
  let last ← IO.ofExcept (spec.getObjValAs? Nat "finish")
  let good ← IO.ofExcept (spec.getObjValAs? Bool "present")
  let both ← IO.ofExcept (spec.getObjValAs? Bool "both")
  let count ← IO.ofExcept (spec.getObjValAs? (Option Nat) "count")
  let tag := s!"{name} {start}–{last}"
  let s ← cutting root finalState start
  let t ← cutting root finalState last
  let g ← expect req c root
  let q ← match ← IO.ofExcept (intake req) with
    | .accepted q => pure q
    | .conflict q _ => do
      check (name == "06-LL-ABC" && !good) s!"{tag} 未预期的全域矛盾"
      pure q
    | .outside => throw (IO.userError s!"{tag} 域外")
  check (q.agrees c root && start ≤ last) s!"{tag} 初见或步序"
  let base ← IO.ofExcept (installGrant req (← IO.ofExcept (Session.start q 1 [])))
  let w := c.compress
  let localDeck := {base with table := {base.table with decks := [(w,.seed s)]}}
  let quick ← IO.ofExcept (localDeck.visit ⟨w,true,last-start,Session.originalAddress 1⟩)
  if both then
    let r ← reference g s (last-start)
    let stops := r.states.filter (complete g)
    check ((if good then stops.contains t else stops.isEmpty) && count.all (· == stops.length))
      s!"{tag} 原停点与旧预期不合"
    let trusted ← full localDeck w (last-start)
    let f ← inspectWindow tag w g r quick true
    let b ← inspectWindow tag w g r trusted false
    echo s!"{tag} 原前缀{r.states.length} 快{repr f} 完整{repr b}"
  else
    check (start == 12 && last == 17 && good && quick.saved.map Hit.state == [t] &&
      quick.keys == [refKey c] && complete g t) s!"{tag} 大放置样本"
    echo s!"{tag} 大放置按原约束仅验快速票，确命中1"

def verify : IO Unit := do
  let rows := (← IO.FS.readFile "audit/joint/propagation/BoundedInputs.jsonl").splitOn "\n"
  let mut cases := 0
  let mut checks := 0
  for line in rows do
    if !line.isEmpty then
      let j ← IO.ofExcept (Json.parse line)
      let name ← IO.ofExcept (j.getObjValAs? String "name")
      let c := atKey j "config"
      let root ← init c
      let t ← play root (arrayList (atKey j "labels"))
      for spec in arrayList (atKey j "checks") do
        trial name c root t spec
        checks := checks+1
      cases := cases+1
  check (cases == 27 && checks == 55) "场景漏验"

end Audit.BoundedRules
