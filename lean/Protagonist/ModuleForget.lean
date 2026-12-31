import Protagonist.ModuleOrdinal

/-! 在同一真实原地址上，将一次完整表见证降到所有部分读取。
    依赖的日历和在场性只涉及观察与原始制作，不要求预设任何部分表通过。 -/
namespace Joint.ModuleSupport
open Rule Machine CastStage SlotRelation

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {c : Context}
    {q : Query} {v : Joint.View} {vs : Target} {t root : State}

structure References (c : Context) (g : Input) (d : Digits) : Prop where
  calendar : ∀ n title note, c.header.calendar.lookup n = some (title,note) → Scheduled d n title
  events : ∀ e ∈ c.events, Scheduled d e.date e.code
  living : ∀ e ∈ c.events, ∀ r, InBatch e r → ∀ a ∈ r.prior.living,
    a ∈ g.names ∨ a = "临时工？"

def FullRow (c : Context) (s : Seed) (g : Input) (d : Digits) : Prop :=
  ∃ source, Requirements c (exactScope s g d) (exactValue source)

theorem all_asked (dec : Decoded s g cap i d) (ok : Casting.Valid (CastWire.expected s g d))
    (seen : References c g d) (row : FullRow c s g d) :
    ∀ u ds ex, Asked g d u ds ex → ∃ ρ, Requirements c (fromAddress s g d u ds ex) ρ := by
  obtain ⟨source,good⟩ := row
  intro u ds ex ask
  have same := to_partial dec ok ask source
  exact ⟨_,same.all
    (fun n title note h => on_date dec ask source (seen.calendar n title note h))
    (fun e mem => on_date dec ask source (seen.events e mem))
    (fun e mem r atBatch a live => occupied dec (seen.living e mem r atBatch a live)) good⟩

theorem parsed_ok (dec : Decoded s g cap i d) (init : Start q (d.json s g) root) :
    Casting.Valid (CastWire.expected s g d) := by
  have begin := init.1
  unfold Flow.beginGame at begin
  obtain ⟨r,parsed,_⟩ := SlotBridge.bindOK.mp begin
  obtain ⟨read,valid⟩ := (Casting.legal_iff _ _).mp parsed
  exact CastWire.decoded_row dec read ▸ valid

theorem keep_from_full (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (hit : exactView q.target t = true) (m : q.header.m ≠ "FS") (aligned : s.m = q.header.m)
    (dec : Decoded s g cap i d) (seen : References (observed t q v) g d)
    (row : FullRow (observed t q v) s g d) :
    ObservationSupport g d (Session.observations q) :=
  keep_from_address cols hit m aligned dec (all_asked dec (parsed_ok dec init) seen row)

end Joint.ModuleSupport
