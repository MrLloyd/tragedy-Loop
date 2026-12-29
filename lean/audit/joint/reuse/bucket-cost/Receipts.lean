import Protagonist.Protocol

open Joint Joint.StepReuse Rule Machine

private def same {α : Type} [BEq α] (a b : Result α) : Bool :=
  match a,b with
  | .ok x,.ok y => x == y
  | .error x,.error y => x == y
  | _,_ => false

private def equalAt (k : StepReuse.Key) : Output k → Output k → Bool :=
  match k with
  | .norm .. => same
  | .exec .. => same

private def traceOf (s : Session) :=
  s.table.trial.newest.map fun e => (e.1,e.2.address,e.2.miss)

def main : IO Unit := do
  let input ← IO.getStdin
  let mut old : Memory := none
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (some s,r) := Joint.request old line | throw (IO.userError "会话")
    let t := s.table.trial
    if let some prev := old then
      if prev.version == s.version then
        let before := traceOf prev
        unless (traceOf s).drop (t.newest.length - before.length) == before do
          throw (IO.userError "旧票变化")
    let mut keys : Std.HashSet StepReuse.Key := {}
    let mut addresses : Std.HashSet String := {}
    for ⟨k,v⟩ in t.newest.reverse do
      let a := v.address
      let source := match a.source with
        | .hint => 0 | .structured => 1 | .raw => 2 | .prior => 3
      let frames := a.path.map fun f => (f.site,f.index,f.occurrence,f.slot)
      let code := (Lean.toJson (source,a.position,frames)).compress
      unless !addresses.contains code && v.miss != keys.contains k do
        throw (IO.userError "重址或未中标志")
      addresses := addresses.insert code
      keys := keys.insert k
      let some cell := t.delta.get? k | throw (IO.userError "缺格")
      unless equalAt k v.answer.value cell.value do throw (IO.userError "答案变化")
    unless keys.size == t.delta.size && t.base.size == 0 do throw (IO.userError "多余格")
    IO.println r.compress
    old := some s
