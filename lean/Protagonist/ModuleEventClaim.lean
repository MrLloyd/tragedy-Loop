import Protagonist.ModuleEventStatement
import Protagonist.ModuleEventLive

/-! 311 真实揭示到主人公身份因子的完整保留。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event Rule.Event.Evidence SlotRelation CastStage Real
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {m k : String} {P : String → Prop}

open Delta
variable {v : Joint.View} {readout : Read} {msg : Message} {after : State}

theorem confession_message (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (auth : v.seat ∈ who)
    (read : Notice.ReadAt root t v.seat readout s after n l ms env mid raw old post wire msg)
    (kind : readout.kind = "揭示") (_nonFS : q.header.m ≠ "FS") (point : n.node.point = 311) :
    Notice.Use.PairOK (observed t q v) r g d readout := by
  refine via_living dec init auth read kind point ?_
  intro start now last sel lbl en gate dest n l ms
  exact live_after dec init auth

end Joint.ModuleSupport.Origin.Track
