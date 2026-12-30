import Protagonist.Protocol

open Lean Joint Rule Machine

private def check (b : Bool) (why : String) : IO Unit := do
  unless b do throw (IO.userError why)

private def live (j : Json) (s : State) (v : Nat) : IO Session := do
  let g ← IO.ofExcept (Rule.Protocol.groupedView Round.program s j "0" false s.log.length)
  let g := g.setObjVal! "audience" (.str "0")
  let .accepted q ← IO.ofExcept (intake g) | throw (IO.userError "单席输入未受理")
  IO.ofExcept (installGrant g (← IO.ofExcept (Session.start q v [])))

private def breadth (root : State) (d : Nat) : IO (List State) := do
  let mut known := [root]
  let mut level := known
  for _ in [:d] do
    let mut next := []
    for s in level do
      for l in (← IO.ofExcept (enabled Round.program s)) do
        next := (← IO.ofExcept (step Round.program s l)) :: next
    known := next ++ known
    level := next
  return known

def main : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "audit/joint/fixtures/same.json"))
  let c ← IO.ofExcept (j.getObjVal? "config")
  let ls ← IO.ofExcept (j.getObjValAs? (List Json) "labels")
  let w := c.compress
  let root ← IO.ofExcept (Flow.beginGame Round.program Round.extra c)
  let goal ← (ls.take 4).foldlM (fun s l => IO.ofExcept (Rule.Protocol.takeStep Round.program s l)) root
  let all ← breadth root 4
  let a ← live c root 1
  let hint : Session.Ticket := ⟨w,true,1,⟨.hint,0,[]⟩⟩
  let structurePage : Session.Ticket := ⟨w,true,2,⟨.structured,1,[]⟩⟩
  let raw : Session.Ticket := ⟨w,false,4,⟨.raw,2,[]⟩⟩
  let z ← IO.ofExcept (a.visit hint)
  check (z.saved.map Hit.state == [root]) "零步停点"
  let b ← IO.ofExcept (z.resume (← live c goal 2))
  let x ← IO.ofExcept (b.visit hint)
  let some first := x.table.decks.lookup w | throw (IO.userError "首层丢失")
  check (first.todo.any (·.rest.isSome) && first.states.length > 1) "首层没有部分叶"
  let y ← IO.ofExcept (x.visit structurePage)
  let some deeper := y.table.decks.lookup w | throw (IO.userError "结构页丢失")
  check (first.states.all deeper.states.contains && deeper.states.length > first.states.length &&
    y.table.trial.newest.all (·.2.miss)) "跨来源重复请求、遗失状态或没有推进"
  let u ← IO.ofExcept (y.resume (← live c goal 3))
  let v ← IO.ofExcept (u.visit raw)
  let some full := v.table.decks.lookup w | throw (IO.userError "原串页丢失")
  let h := v.plan.q.target
  let want := all.filter (exactView h)
  let got := (v.saved.map Hit.state).filter (·.log.length ≤ 4)
  check (v.table.trial.newest.all (·.2.miss) && deeper.states.all full.states.contains &&
    full.states.eraseDups.length == full.states.length) "旧工作重新请求或丢失、节点重复"
  check (want.contains goal && got.all want.contains && want.all got.contains &&
    got.length == want.eraseDups.length) "深度四内双向差分失败"
  IO.println s!"FS/0 零步 → 提示 → 结构 → 同目标追加 → 原串。节点 {first.states.length}/{deeper.states.length}/{full.states.length}，深度四内相容 {got.length}，跨来源旧请求 0。"
