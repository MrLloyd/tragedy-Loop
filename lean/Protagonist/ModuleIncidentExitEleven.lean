import Protagonist.ModuleIncidentSilverWalk

namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

open Delta.StartRound
variable {guard : E} {dest : Exit} {k : String} {ctx : Row}

/-! 银色子弹只约束已收到的首个换阶段盘差，不臆测提前终止的后缀。 -/
theorem silver_exit (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (_loaded : ∃ p, Make.loadSlots z.m p = .ok g.p)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (line : d.ordered.lookup e.date = some (e.code,note,"MC.E11",actor))
    (yes : e.announced = true) (notCat : actor ≠ "黑猫") :
    (e.exit.map (·.post.phase)).all (· == "轮末") = true := by
  obtain ⟨s,u,x,pre,tail,middle,late,n,l,ms,env,mid,raw,old,post,wire,h,head,_⟩ :=
    event_section init dec reach mem
  have stable : Unchanged middle := fun y m =>
    h.stable _ (by rw [h.body];exact List.mem_append_left _ (List.mem_append_right _ m))
  have safe := intact_origin dec init
  have base : Within root u := ⟨h.after,(announced head init.1).2.1,(announced head init.1).2.2⟩
  have near := base.last init.1 safe h.seat h.walk stable
  rcases h.ending with ⟨none,_⟩|⟨r,y,_,eq,hop,_,seen,changeP,_⟩
  · rw [none];rfl
  obtain ⟨n,l,_,norm,lab,ran,sent,_⟩ := hop.ran
  have step := ActualStep.mk norm lab ran sent
  obtain ⟨_,_,_,leg⟩ := step.transit init.1 near.prev
  have pending := silver_walk dec init head line yes notCat h.seat h.walk stable leg.pc
  have valid := (near.step init.1 step).1
  have test := List.all_eq_true.mp tail_check _ leg.mem
  rw [List.contains_iff_mem.mpr valid,Bool.not_true,Bool.false_or,
    beq_eq_false_iff_ne.mpr pending.not_shift,Bool.false_or] at test
  have before := panel_phase init.1 near.prev h.seat safe
  have afterP := panel_phase init.1 (.extend near.prev step.edge) h.seat safe
  rw [Read.changed,seen.before,seen.after] at changeP
  have diff : y.now.lookup "phase" ≠ x.now.lookup "phase" := by
    rw [before,afterP]
    simpa using changeP
  rw [eq]
  change (r.post.phase == "轮末") = true
  rw [seen.after,beq_iff_eq]
  rcases Bool.or_eq_true_iff.mp test with keep|last
  · exact False.elim (diff (leg.unchanged keep))
  have result := tail_result init.1 near leg last
  split at result
  · exact False.elim (diff result)
  exact (V.key.inj (Option.some.inj (afterP.symm.trans result))).2

end Joint.ModuleSupport.Origin.Incident
