import Protagonist.Protocol

open Joint Lean

def ensureCost (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError "受控请求或回执不符")

-- 仅在协议返回后读取本页的票。散列只在临时管道内供分布统计。
def tickets (s : Session) (skip : Nat) : IO Unit := do
  let t := s.table.trial
  let n := t.newest.length
  IO.eprintln s!"page {s.version} {s.turn} {s.table.consumed} {t.base.size} {t.delta.size} {n} {s.saved.length}"
  for ⟨k,r⟩ in (t.newest.take (n-skip)).reverse do
    let a := r.address
    let src := match a.source with
      | .hint => "P" | .structured => "F" | .raw => "U" | .prior => "A"
    let (op,h,p) := match k with
      | .norm w x => ("norm", hash (w,x.log.length), 0)
      | .exec w x y _ => ("exec", hash (w,x.log.length), y.node.point)
    let mut origin := a.position
    unless r.miss do
      let some z := t.newest.find? (fun e => e.2.miss && e.1 == k)
        | throw (IO.userError "复用缺首票")
      origin := z.2.address.position
    IO.eprintln s!"ticket {src} {a.position} {op} {r.miss} {origin} {a.path.length} {h} {p} {hash k}"

@[extern "cost_walk"] opaque walkCost {α : Type} (x : @& α) : IO UInt64

-- 一次性快照。先标记去表会话可达对象，再按下列顺序归入首次触及的一组。
def heapCost (s : Session) : IO Unit := do
  let bare ← walkCost s.strip
  let mut answers : UInt64 := 0
  let mut norms : UInt64 := 0
  let mut keys : UInt64 := 0
  let mut paths : UInt64 := 0
  let t := s.table.trial
  for ⟨k,r⟩ in t.newest do
    let v ← walkCost r.answer.value
    if let .exec .. := k then answers := answers + v else norms := norms + v
  for ⟨k,r⟩ in t.newest do
    keys := keys + (← walkCost k)
    paths := paths + (← walkCost r.address)
  let tail ← walkCost s
  IO.eprintln s!"heap {bare} {answers} {norms} {keys} {paths} {tail}"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut old : Memory := none
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let (some s,r) := request old line | throw (IO.userError "请求失败")
    ensureCost (Key.fld r "status" == .str "partial")
    IO.println r.compress
    let skip := if old.map (·.version) == some s.version then
        (old.map (·.table.trial.newest.length)).getD 0 else 0
    tickets s skip
    if s.version == 2 then
      let some prev := old | throw (IO.userError "缺旧项")
      let [x] := prev.saved | throw (IO.userError "旧项数变化")
      heapCost s
      let q := s.plan.q
      let start ← IO.monoNanosNow
      let f := forest true q.target x.state (q.budget 0)
      ensureCost (!f.failed)
      let stop ← IO.monoNanosNow
      ensureCost (s.saved.reverse.map Hit.state == f.states &&
        s.saved.all (fun z => z.writing == x.writing && z.candidate == x.candidate))
      IO.eprintln s!"forest {q.budget 0} {f.steps} {f.cuts} {f.states.length} {stop-start}"
    old := some s
