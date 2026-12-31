import Protagonist.ModulePlacedTail

/-! 204 回读前一步已发出的真实揭示。保留首步自身死时来源，末日只读合法放置日。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
open Announcement
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

theorem delayed_sources (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (auth : a ∈ who) : laterSource root a := by
  intro s t u n l ms n' l' ms' prev act pc src next
  have middle := Reach.extend prev act.edge
  obtain ⟨_,_,_,edge⟩ := act.transit init prev
  obtain ⟨env,mid,raw,old,post,wire,h⟩ := from_step init prev act.norm act.lab act.sent
  obtain ⟨r,_,_,_,_,_,later⟩ := from_step init middle next.norm next.lab next.sent
  have full := (Invariant.reachable_layout init prev).1
  have full' := (Invariant.reachable_layout init middle).1
  obtain ⟨point,loop,update⟩ := recorded init middle pc next later
  have direct : keyWrites n.node = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at src
    rcases src with x|x|x|x|x <;> rw [keyWrites,x] <;> decide
  have stable := (time_usable h full direct).2
  have loops : loopN t = loopN s := by
    simp only [loopN,Invariant.nat,edge.unchanged (k:="loop") (List.all_eq_true.mp stable _ (by decide))]
  have days : dayN t = dayN s := by
    simp only [dayN,Invariant.nat,edge.unchanged (k:="day") (List.all_eq_true.mp stable _ (by decide))]
  have empty (k : Nat) : ¬announcedAt (slice t a ms') (loopN s) k := by
    rintro ⟨_,mem,key,_⟩
    exact next.quiet init middle (by rw [point];decide) mem key.1
  refine ⟨?_,loop.trans loops⟩
  intro k bound
  have valid : k ≤ daysN t := by rw [(limit_fixed act.edge).2];exact bound
  rw [announced_append,or_iff_left (empty k),update _ valid,loops,days]
  by_cases commit : n.node.point = 203
  · have prior : stableField n.node "keyDays" := by
      have only : program.nodes.all (fun m => m.point != 203 || stableField m "keyDays") := by
        decide +kernel
      simpa [commit] using List.all_eq_true.mp only _ h.node
    have same : gotKey t k ↔ gotKey s k := by
      simp only [gotKey,Invariant.items,edge.unchanged prior]
    obtain ⟨_,rfl⟩ := Notice.Use.at_203 init prev act.norm h commit
    rw [same,witnessed init safe auth prev act h stable,active_iff h commit full auth,
      shifted (r:=r) h commit act.ran full full']
  · have detail := (Bool.and_eq_true_iff.mp (at_jump edge pc)).2
    simp only [bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
      List.contains_iff_mem,beq_iff_eq,commit,false_or] at detail
    have alien := arrived init prev edge.pc detail.1.1
    obtain ⟨i,issued⟩ := alien
    have same := Announcement.transfer detail.1.2 act.ran (issued [])
    simp only [no_report (env:=r) same full',false_and,and_false,or_false]
    rcases detail.2 with known|⟨steady,quiet⟩
    · exact direct_sources init safe auth prev act known _ bound
    · exact preserved_keys init prev act steady (by simpa using quiet) _ bound

theorem all_dates (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (auth : a ∈ who) : MatchingKeys root a :=
  dates_match init safe auth (direct_sources init safe auth) (delayed_sources init safe auth)

theorem placement_complete {z g d cap i q v r} (dec : Decoded z g cap i d)
    (init : Start q (d.json z g) root) (loaded : ∃ p, Make.loadSlots z.m p = .ok g.p)
    (reach : Reach program root t) (other : q.header.m ≠ "FS")
    (shapes : ∀ x ∈ (observed t q v).notifications, isKey x → ∃ a, x.msg = ("揭示",[a,"密钥"]))
    (identity : ∀ x ∈ (observed t q v).notifications,
      Origins.IdentityOK (observed t q v) (exactScope z g d) d x)
    (mem : r ∈ (observed t q v).notifications) :
    Origins.PlacementOK (observed t q v) (exactScope z g d) r :=
  placement_observed dec init reach other (synchronized_keys dec init loaded other
    (all_dates init.1 (intact_origin dec init)) shapes identity) mem

end Joint.ModuleSupport.Delta
