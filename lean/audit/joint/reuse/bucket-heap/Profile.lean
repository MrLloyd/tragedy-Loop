import Protagonist.Protocol

open Joint Rule Lean

/-! 仅测量 c1 追加成功后的快照。按发生顺序、指针首次触及归属。 -/
@[extern "cost_walk"] opaque visit {α : Type} (x : @& α) : IO UInt64

def commonTail (xs ys : Row) : Nat := Id.run do
  let mut n := 0
  for x in xs.reverse, y in ys.reverse do
    if x != y then break
    n := n+1
  return n

def account : (k : StepReuse.Key) → StepReuse.Output k → IO Unit
  | .norm .., v => do IO.eprintln s!"norm {← visit v}"
  | .exec _ before _ _, v => do
    let .ok after := v | throw (IO.userError "意外失败票")
    let mut values : UInt64 := 0
    let mut pairs : UInt64 := 0
    for x in after.now do
      values := values + (← visit x.2) + (← visit x.1)
      pairs := pairs + (← visit x)
    let row ← visit after.now
    let pc ← visit after.pc
    let mut events : UInt64 := 0
    for e in after.log do
      events := events + (← visit e)
    let log ← visit after.log
    let shell ← visit v
    let n := commonTail before.now after.now
    IO.eprintln s!"exec {after.now.length} {n} {values} {pairs} {row} {pc} {events} {log} {shell}"

def snapshotCost (s : Session) : IO Unit := do
  let bare ← visit s.strip
  let t := s.table.trial
  IO.eprintln s!"page {bare} {t.base.size} {t.delta.size} {t.newest.length}"
  for ⟨k,r⟩ in t.newest.reverse do
    unless r.miss do throw (IO.userError "意外命中")
    account k r.answer.value
  let mut keys : UInt64 := 0
  let mut paths : UInt64 := 0
  for ⟨k,r⟩ in t.newest do
    keys := keys + (← visit k)
    paths := paths + (← visit r.address)
  let rest ← visit s
  IO.eprintln s!"rest {keys} {paths} {rest}"

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut old : Memory := none
  for i in [1:3] do
    let line ← stdin.getLine
    let (some s,r) := Joint.request old line | throw (IO.userError "缺会话")
    unless s.version == i && Key.fld r "status" == .str "partial" do
      throw (IO.userError "请求失败")
    IO.println r.compress
    if i == 2 then snapshotCost s
    old := some s
