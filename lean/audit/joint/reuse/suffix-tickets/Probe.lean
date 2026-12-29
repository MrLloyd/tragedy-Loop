import Protagonist.Protocol
import Std.Data.HashSet

open Lean Joint
deriving instance Hashable for StepReuse.Source, StepReuse.Frame, StepReuse.Address

namespace ReuseAudit

private def tag : StepReuse.Source → String
  | .hint => "P"
  | .structured => "F"
  | .raw => "U"
  | .prior => "A"

structure Audit where
  v : Nat := 0
  turn : Nat := 0
  prior : Nat := 0
  n : Nat := 0
  seen : Std.HashMap StepReuse.Key (String × Nat × Nat) := {}
  addresses : Std.HashSet StepReuse.Address := {}

def inspect (prev : Audit) (s : Session) (i : Nat) : IO Audit := do
  let t := s.table.trial
  let old : Audit := if s.version == prev.v then prev else {v := s.version}
  let n := t.newest.length
  unless s.table.grant.isSome && t.base.size == 0 && n >= old.n do
    throw (IO.userError "许可、底表或票数")
  let mut index := old.seen
  let mut positions := old.addresses
  let mut tickets : Array String := #[]
  for ⟨k,r⟩ in (t.newest.take (n-old.n)).reverse do
    let a := r.address
    let pos := a.position
    let src := tag a.source
    let op := match k with | .norm .. => "N" | .exec .. => "E"
    let kind := match a.source with
      | .prior => old.prior <= pos && pos < s.table.consumed
      | _ => old.turn <= pos && pos < s.turn &&
            src == (if pos % 3 == 0 then "P" else if pos % 3 == 1 then "F" else "U")
    unless kind && !positions.contains a && (t.delta.get? k).isSome do
      throw (IO.userError "重复地址、来源、位置或缺格")
    positions := positions.insert a
    let found := index[k]?
    unless found.isNone == r.miss do throw (IO.userError "重复未中或无首票")
    let origin := found.getD (src,pos,i)
    if r.miss then index := index.insert k origin
    let scope := if r.miss then "miss" else if origin.2.2 != i then "old"
                 else if origin.1 != src || origin.2.1 != pos then "other" else "same"
    tickets := tickets.push s!"{src} {op} {scope} {origin.1}"
  unless index.size == t.delta.size && positions.size == n do throw (IO.userError "唯一计数不符")
  IO.println (Json.mkObj [("v",toJson s.version),("turn",toJson s.turn),
    ("consumed",toJson s.table.consumed),("entries",toJson s.table.entries.length),
    ("keys",toJson index.size),("n",toJson n),("tickets",toJson tickets)]).compress
  return ⟨s.version,s.turn,s.table.consumed,n,index,positions⟩
end ReuseAudit

def main (args : List String) : IO Unit := do
  let [fixture] := args | throw (IO.userError "需要固定验收文件")
  let rows ← IO.FS.lines fixture
  let mut old : Joint.Memory := none
  let mut audit : ReuseAudit.Audit := {}
  for line in rows, i in [:rows.size] do
    let (next,reply) := Joint.request old line
    let some s := next | throw (IO.userError "缺会话")
    IO.println reply.compress
    audit ← ReuseAudit.inspect audit s i
    old := next
