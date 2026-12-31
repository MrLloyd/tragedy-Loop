import Protagonist.ModuleEventFailureControl

/-! 控制点的消息来源与写入效果。除真实 311 之外，没有任何一步能产生
    新死者。未送出主死与失败时，原来清空的两项要求继续保持清空。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace EventFailure
open Prior Origin.Incident
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {note key actor : String} {middle late : List Read}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


theorem no_failure (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s)
    (h : FromStep s n l ms env mid raw old post wire) (quiet : passive n.node = true) :
    ¬sentFailure (slice s a ms) := by
  rintro ⟨b,mem,kind⟩
  obtain ⟨ok,m,inside,_,tag,_⟩ := Tagged.receipt init prev h mem
    (by unfold Read.kind at kind;rw [Action.relevant,kind];rfl)
  rw [kind] at tag ok
  rw [passive,ok,Bool.not_true,Bool.false_or] at quiet
  obtain ⟨_,_,hit,_⟩ := Tagged.message h.decoded inside
  rw [tag] at hit
  have cert := Tagged.clean_ok (by intros;contradiction) (by intros;contradiction)
    (Tagged.none_acc env) quiet h.read
  exact (by decide : Tagged.allowed 0 "失败" ≠ true) (cert _ hit _ _ rfl _ _ rfl)

theorem no_master (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s)
    (h : FromStep s n l ms env mid raw old post wire)
    (quiet : Tagged.allowed n.node.point "主人公死亡" ≠ true) :
    ¬hero (slice s a ms) := by
  rintro ⟨b,mem,kind⟩
  have ok := (Tagged.receipt init prev h mem
    (by unfold Read.kind at kind;rw [Action.relevant,kind];rfl)).1
  rw [kind] at ok;exact quiet ok

theorem no_loss (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (prev : Reach Round.program root s) (act : ActualStep s t n l ms) (seat : a ∈ who)
    (shape : n.node.point = 42 ∨ stableField n.node "dead" = true) :
    ¬killed (exactScope r g d) (slice s a ms) := by
  have hop : Hop a s t (slice s a ms) := ⟨_,_,_,act.norm,act.lab,act.ran,act.sent,rfl⟩
  have safe := intact_origin dec init
  rw [death_iff init.1 safe prev hop]
  rintro ⟨k,dead,absent,_⟩
  have was := Sites.reachable init.1 prev seat safe
  have now := Sites.reachable init.1 (.extend prev act.edge) seat safe
  have known := (now.dead _).mp dead
  apply absent
  apply (was.dead _).mpr
  rcases shape with hero|stable
  · exact (Track.hero_impact init.1 prev act hero).2 known
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 prev
  rw [Invariant.items,tr.unchanged stable] at known
  exact known

theorem stayed (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s) (act : ActualStep s t n l ms)
    (h : FromStep s n l ms env mid raw old post wire) (seat : a ∈ who)
    (inPhase : n.node.point ∈ points) (clean : clear s)
    (no : ¬sentFailure (slice s a ms)) (quiet : ¬hero (slice s a ms)) : clear t := by
  rcases (at_point h.node inPhase).2.2.2.1 with ((point|trigger)|exit)
  · exact step_no_hero init prev act h seat (by simpa using point) clean quiet
  · have safe := tail_clear init prev act h trigger clean.1
    have out := trigger_iff init prev h trigger seat
    have absent : ¬fatal s := fun yes => no (out.mpr ⟨yes,safe,clean.2⟩)
    obtain ⟨one,two⟩ := trigger_write init prev act h trigger
    exact ⟨mt one.mp clean.1, fun hit => clean.2 ((two.mp hit).resolve_right absent)⟩
  · exact ⟨mt (exit_preserved init prev act h exit (.inl rfl)).mp clean.1,
      mt (exit_preserved init prev act h exit (.inr rfl)).mp clean.2⟩

end EventFailure

end Joint.ModuleSupport.Delta
