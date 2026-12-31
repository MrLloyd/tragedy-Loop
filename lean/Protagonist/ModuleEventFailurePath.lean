import Protagonist.ModuleEventFailureStep

/-! 第七阶段完整步归纳。不论有多少次事件段、跟随或布道者选择，
    失败消息始终有前面的死亡见证。无两种公告的前缀若仍有这样的死者，
    控制点只能停留在尚未提交该死时效果的位置。 -/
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


structure Report (p : Scope) (s : State) (xs : List Read) : Prop where
  seen : sentFailure xs → killed p xs
  waiting : pending s → killed p xs
  absent : ¬sentFailure xs → ¬hero xs → clear s ∧ (killed p xs → pending s)

theorem failure_append : sentFailure (xs ++ rs) ↔ sentFailure xs ∨ sentFailure rs := by
  simp only [sentFailure,List.mem_append,or_and_right,exists_or]

theorem hero_append : hero (xs ++ rs) ↔ hero xs ∨ hero rs := by
  simp only [hero,List.mem_append,or_and_right,exists_or]

theorem killed_append {p : Scope} : killed p (xs ++ rs) ↔ killed p xs ∨ killed p rs := by
  simp only [killed,List.mem_append,or_and_right,exists_or]

theorem waiting {z} (pc : s.pc = pcAt z) (node : z ∈ touched) (hit : fatal s) : pending s :=
  ⟨hit,z,node,pc⟩

theorem forward (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (prev : Reach Round.program root s) (seat : a ∈ who) (act : ActualStep s t n l ms)
    (frame : Frame d root a e s n)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (cause : killed (exactScope r g d) (slice s a ms)) : pending t := by
  have pt := Frame.point frame init.1 (intact_origin dec init) act
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 prev
  have point : n.node.point = 311 := by
    rcases (at_point tr.mem pt).2.2.1 with (yes|special)|stable
    · exact yes
    · exact False.elim (no_loss dec init prev act seat (.inl special) cause)
    · exact False.elim (no_loss dec init prev act seat (.inr stable) cause)
  have yes := (killed_311 dec init prev seat act point frame line).mp cause
  obtain ⟨j,hi,pc⟩ := Track.failure_next dec init prev act point yes
  refine waiting pc ?_ yes
  rw [touched,triggers,List.flatMap_append]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem
    (List.mem_range.mpr hi),List.mem_cons_self⟩)

theorem Report.advance (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (prev : Reach Round.program root s) (seat : a ∈ who) (act : ActualStep s t n l ms)
    (frame : Frame d root a e s n)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (before : Report (exactScope r g d) s xs) :
    Report (exactScope r g d) t (xs ++ slice s a ms) := by
  have pt := Frame.point frame init.1 (intact_origin dec init) act
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 prev
  have shape := at_point tr.mem pt
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 prev act.norm act.lab act.sent
  constructor
  · rw [failure_append,killed_append]
    rintro (earlier|fresh)
    · exact .inl (before.seen earlier)
    rcases shape.2.2.2.2.1 with trigger|quiet
    · have yes := ((trigger_iff init.1 prev h trigger seat).mp fresh).1
      simp only [onTrigger,Bool.and_eq_true,List.contains_iff_mem] at trigger
      exact .inl (before.waiting (EventFailure.waiting tr.pc trigger.1.1.1.1.1 yes))
    · exact False.elim (no_failure init.1 prev h quiet fresh)
  · intro active
    rw [killed_append]
    rcases (at_wait tr pt).1 active with point|⟨was,_⟩
    · exact .inr ((killed_311 dec init prev seat act point frame line).mpr active.1)
    · exact .inl (before.waiting was)
  · rw [failure_append,hero_append,killed_append]
    intro noLoss noHero
    obtain ⟨clean,pending⟩ := before.absent (fun h => noLoss (.inl h)) (fun h => noHero (.inl h))
    have quiet : ¬sentFailure (slice s a ms) := fun h => noLoss (.inr h)
    refine ⟨stayed init.1 prev act h seat pt clean quiet (fun h => noHero (.inr h)),?_⟩
    rintro (earlier|fresh)
    · have on := pending earlier
      apply ((at_wait tr pt).2 on).resolve_left
      intro yes
      have safe := tail_clear init.1 prev act h yes clean.1
      exact quiet ((trigger_iff init.1 prev h yes seat).mpr ⟨on.1,safe,clean.2⟩)
    · exact forward dec init prev seat act frame line fresh

end EventFailure

end Joint.ModuleSupport.Delta
