import Protagonist.Protocol
import Std.Data.HashSet

/-! 只链接到验收程序。C 探针把原串和正式调用实参送入以下导出函数。
    计数用日志标签，不使用求解器键的哈希、计划号、页号或批号。 -/

open Lean Joint Rule Machine

namespace Actual

deriving instance Hashable for Rule.Kind, Ty, V, Mode, Label

structure Prefix where
  word : String
  path : List Label
  deriving DecidableEq, Hashable

inductive Visited where
  | norm (parent : Prefix)
  | edge (parent : Prefix) (action : Label)
  deriving DecidableEq, Hashable

def Visited.parent : Visited → Prefix
  | .norm p | .edge p _ => p

def project : StepReuse.Key → Visited
  | .norm w s => .norm ⟨w, s.log.map Event.label⟩
  | .exec w s _ l => .edge ⟨w, s.log.map Event.label⟩ l

structure Log where
  words : Array String := #[]
  roots : Array String := #[]
  calls : Array Visited := #[]
  bad : Bool := false
  cuts : Nat := 0
  found : Nat := 0
  wrongCut : Nat := 0
  picks : Array (Nat × Nat) := #[]
  visits : Array String := #[]
  deriving Inhabited

initialize events : IO.Ref Log ← IO.mkRef {}
initialize pending : IO.Ref (Option StepReuse.Key) ← IO.mkRef none
initialize once : IO.Ref (Option StepReuse.Key) ← IO.mkRef none

@[export trace_pick] def pick (s : Session) : IO Unit := do
  events.modify fun e => {e with picks := e.picks.push (s.turn, s.prior.length)}

@[export trace_visit] def visit (k : Session.Ticket) : IO Unit := do
  events.modify fun e => {e with visits := e.visits.push k.w}

@[export trace_word] def word (w : String) : IO Unit := do
  events.modify fun e => {e with words := e.words.push w}

@[export trace_root] def root (j : Json) : IO Unit := do
  let some w := (← events.get).words.back? | events.modify fun e => {e with bad := true}
  let ok := (Json.parse w).toOption == some j
  events.modify fun e => {e with roots := e.roots.push w, bad := e.bad || !ok}

@[export trace_key] def key (k : StepReuse.Key) : IO Unit := do
  pending.set (some k)
  if (← once.get).isNone then
    if let .exec .. := k then once.set (some k)

@[export trace_norm] def norm (s : State) : IO Unit := do
  let some (.norm w prev) := ← pending.get | events.modify fun e => {e with bad := true}
  let op := Visited.norm ⟨w, s.log.map Event.label⟩
  events.modify fun e => {e with calls := e.calls.push op, bad := e.bad || s != prev}

@[export trace_exec] def exec (s : State) (n : Normal) (l : Label) : IO Unit := do
  let some (.exec w prev old choice) := ← pending.get | events.modify fun e => {e with bad := true}
  let op := Visited.edge ⟨w, s.log.map Event.label⟩ l
  events.modify fun e => {e with calls := e.calls.push op, bad := e.bad || s != prev || n != old || l != choice}

-- 独立从日志首项累加每席消息和组列，找最后一个同时命中的位置。
def latest (t : Target) (s : State) : Option Nat := Id.run do
  let mut cols := t.map fun v => {v with msgs := [], counts := []}
  let mut ans := if cols == t then some 0 else none
  for e in s.log, i in [:s.log.length] do
    let groups := Rule.Protocol.choiceGroups (t.map View.seat) [e]
    cols := cols.zipIdx.map fun (v,k) =>
      {v with
        msgs := v.msgs ++ (Machine.project v.seat e.messages).map canon
        counts := v.counts ++ groupColumn groups k}
    if cols == t then ans := some (i+1)
  return ans

@[export trace_cut] def cut (a : List (Nat × Target)) (s : State) (r : Option (Nat × Nat)) : IO Unit := do
  let expected := a.findSome? fun (v,t) => (latest t s).map (v, ·)
  events.modify fun e =>
    {e with
      cuts := e.cuts+1
      found := e.found+(if expected.isSome then 1 else 0)
      wrongCut := e.wrongCut+(if expected != r then 1 else 0)}

structure Seen where
  words : Std.HashSet String := {}
  roots : Std.HashSet String := {}
  operations : Std.HashSet Visited := {}
  generated : Std.HashSet Prefix := {}

structure Counts where
  parsed : Nat := 0
  starts : Nat := 0
  normal : Nat := 0
  edges : Nat := 0
  firstAtOldPrefix : Nat := 0
  duplicateParse : Nat := 0
  duplicateRoot : Nat := 0
  duplicateNormal : Nat := 0
  duplicateEdge : Nat := 0
  deriving ToJson

def audit (prev : Seen) (data : Log) : Seen × Counts := Id.run do
  let mut seen := prev
  let mut counts : Counts := {}
  for w in data.words do
    if seen.words.contains w then counts := {counts with duplicateParse := counts.duplicateParse+1}
    seen := {seen with words := seen.words.insert w}
  for w in data.roots do
    if seen.roots.contains w then counts := {counts with duplicateRoot := counts.duplicateRoot+1}
    seen := {seen with roots := seen.roots.insert w, generated := seen.generated.insert ⟨w,[]⟩}
  for op in data.calls do
    let old := seen.operations.contains op
    if !old && prev.generated.contains op.parent then
      counts := {counts with firstAtOldPrefix := counts.firstAtOldPrefix+1}
    match op with
    | .norm _ =>
      counts := {counts with
        normal := counts.normal+1
        duplicateNormal := counts.duplicateNormal + (if old then 1 else 0)}
    | .edge p l =>
      counts := {counts with
        edges := counts.edges+1
        duplicateEdge := counts.duplicateEdge + (if old then 1 else 0)}
      seen := {seen with generated := seen.generated.insert ⟨p.word,p.path ++ [l]⟩}
    seen := {seen with operations := seen.operations.insert op}
  return (seen, {counts with parsed := data.words.size, starts := data.roots.size})

@[extern "repeat_old_edge"] opaque repeatEdge (p : Program) (s : State) (n : Normal) (l : Label) : IO Unit

def injectEdge : IO Unit := do
  let some k@(.exec _ s n l) := ← once.get | throw (IO.userError "缺少旧边")
  pending.set (some k)
  repeatEdge Round.program s n l

def corrupt (s : Session) (fault : String) : IO Session := do
  if fault == "reset" then return {s with turn := 0}
  if fault == "drop" then
    let mut changed := false
    let mut ds := []
    for (w,d) in s.table.decks do
      if !changed && d.todo.length > 1 then
        -- 删除一个确有兄弟、尚未求正规形的续点，保留其他状态及单步表。
        let leaf := d.todo.find? fun x => x.rest.isNone && d.todo.any (fun y =>
          let a := x.state.log.map Event.label
          let b := y.state.log.map Event.label
          a != b && a.dropLast == b.dropLast)
        if let some l := leaf then
          changed := true
          ds := (w,{d with todo := d.todo.filter (·.state != l.state)}) :: ds
          continue
      ds := (w,d) :: ds
    unless changed do throw (IO.userError "缺少未访兄弟")
    return {s with table := {s.table with decks := ds.reverse}}
  return s

def compareOps (s : Session) (oldN : Nat) (log : Log) (seen : Seen) : Bool × Nat :=
  let t := s.table.trial
  let entries := t.newest
  let tickets := (entries.take (entries.length-oldN)).reverse
  let misses := tickets.filterMap fun ⟨k,r⟩ => if r.miss then some (project k) else none
  let linked := !log.bad && misses == log.calls.toList && entries.length >= oldN &&
    t.delta.size + t.base.size == seen.operations.size && s.table.entries.length == seen.words.size
  (linked,tickets.length-misses.length)

def inspect (old : Memory) (s : Session) (work : Nat) (prev : Seen) : IO Seen := do
  let log ← events.get
  let (seen,counts) := audit prev log
  let oldTurn := (old.map Session.turn).getD 0
  let same := old.any (·.version == s.version)
  let backlog := (old.map fun p =>
    if same then p.prior.length else (p.table.decks.map Prod.fst).eraseDups.length).getD 0
  let expected := (Array.range work).map fun i => (oldTurn + (i-backlog),backlog-i)
  let readdress := log.picks != expected || s.turn != oldTurn + (work-backlog) ||
    s.prior.length != backlog-work
  let oldN := if same then (old.map fun p => p.table.trial.newest.length).getD 0 else 0
  let (linked,reads) := compareOps s oldN log seen
  let mut nodes : Std.HashSet Prefix := {}
  let mut broken := false
  for (w,d) in s.table.decks do
    for st in d.states do
      let k : Prefix := ⟨w, st.log.map Event.label⟩
      if nodes.contains k || !seen.generated.contains k then broken := true
      nodes := nodes.insert k
  -- 每个成功边恰好产生一个非根，允许初见不合的开局不入树。
  if nodes.size != seen.generated.size - seen.roots.size + s.table.decks.length then broken := true
  let rootReads := log.visits.size - log.words.size
  IO.println (Json.mkObj [
    ("counts",toJson counts),("turn",toJson s.turn),("pending",toJson s.prior.length),
    ("rootReads",toJson rootReads),("cellReads",toJson reads),
    ("nodes",toJson nodes.size),("lostBranch",toJson broken),("reset",toJson readdress),
    ("cutTests",toJson log.cuts),("matched",toJson log.found),
    ("cutErrors",toJson log.wrongCut),("linked",toJson linked)]).compress
  return seen

end Actual

def main (args : List String) : IO Unit := do
  let fault := args.headD ""
  let mut mem : Memory := none
  let mut seen : Actual.Seen := {}
  let input ← IO.getStdin
  let mut i := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let work ← IO.ofExcept <| (Json.parse line).bind (·.getObjValAs? Nat "work")
    Actual.events.set {}
    Actual.pending.set none
    let before ← if i == 1 then mem.mapM (fun s => Actual.corrupt s fault) else pure mem
    let (next,reply) := Joint.request before line
    IO.println reply.compress
    let some s := next | throw (IO.userError "无会话")
    if i == 1 && fault == "repeat" then Actual.injectEdge
    seen ← Actual.inspect mem s work seen
    mem := next
    i := i+1
