import Protagonist.ModuleIncidentSilverDemand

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

/-! 同段的每条实际控制边上携带首批、结束标志或未清要求。
    首次换相前，第 44 步不能已经执行。 -/

def PendingEnd (s : State) (k : String) :=
  (k ∈ ["七虚位","七段"] ∧ Primed true s.now) ∨
  (k = "七提交" ∧ Prepared true s.now) ∨
  (earlyTerm k = true ∧ s.now.lookup "eventEnd" = some (.b true)) ∨
  (asking.contains k = true ∧ wants s)

theorem PendingEnd.not_shift (h : PendingEnd s k) : k ≠ "进入交替" := by
  rintro rfl
  rcases h with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
  · exact (by decide : "进入交替" ∉ ["七虚位","七段"]) h
  all_goals contradiction

theorem silver_next (init : Flow.beginGame program extra j = .ok root)
    (h : Within root s) (afterP : Within root t)
    (act : ActualStep s t n l ms) (leg : Transit s t l n env guard dest)
    (pc : t.pc = pcAt k) (pending : PendingEnd s n.node.key) : PendingEnd t k := by
  obtain ⟨valid,late,_⟩ := h.step init act
  have rule := List.all_eq_true.mp progress_checked _ leg.mem
  rw [List.contains_iff_mem.mpr valid,Bool.not_true,Bool.false_or,beq_eq_false_iff_ne.mpr late,
    Bool.false_or,beq_eq_false_iff_ne.mpr pending.not_shift,Bool.false_or] at rule
  have arc := List.all_eq_true.mp rule (guard,dest) leg.entry
  rw [leg.jump pc,progressRule] at arc
  rcases pending with ⟨early,ready⟩|⟨last,applied⟩|⟨active,marked⟩|⟨askingNow,demand⟩
  · rcases List.mem_cons.mp early with virtual|main
    · have holding := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp on_path _ leg.mem)).1
      rw [virtual,bne_self_eq_false,Bool.false_or] at holding
      obtain ⟨unchanged,flow⟩ := Bool.and_eq_true_iff.mp holding
      have jump := List.all_eq_true.mp flow (guard,dest) leg.entry
      rw [leg.jump pc] at jump
      obtain ⟨xs,saved,ok⟩ := ready
      refine .inl ⟨by rw [show k = "七段" from beq_iff_eq.mp jump];decide,
        xs,(leg.unchanged unchanged).trans saved,ok⟩
    · exact .inr (.inl (selected_fixed init h.prev act leg (List.mem_singleton.mp main) ready pc))
  · have checked := List.all_eq_true.mp first_commit _ leg.mem
    rw [last,bne_self_eq_false,Bool.false_or] at checked
    obtain ⟨commit,next⟩ := Bool.and_eq_true_iff.mp checked
    have jump := List.all_eq_true.mp next (guard,dest) leg.entry
    rw [leg.jump pc] at jump
    exact .inr (.inr (.inl ⟨jump,silver_write init h.prev leg commit (.inr applied)⟩))
  · have no : asking.contains n.node.key = false := by simpa using (Bool.and_eq_true_iff.mp active).2
    have diff : n.node.key ≠ "事件步尾" := by intro eq;rw [eq] at no;contradiction
    rw [if_neg (by simp [diff]),no,if_neg (by decide)] at arc
    right;right
    rcases Bool.or_eq_true_iff.mp arc with use|keep
    · obtain ⟨late,write⟩ := Bool.and_eq_true_iff.mp use
      exact .inr ⟨late,ask_end init h leg write marked⟩
    obtain ⟨early,which⟩ := Bool.and_eq_true_iff.mp keep
    refine .inl ⟨early,?_⟩
    rcases Bool.or_eq_true_iff.mp which with stable|commit
    · rwa [leg.unchanged stable]
    · exact silver_write init h.prev leg commit (.inl marked)
  · split at arc
    · have exit := tail_result init h leg arc
      rw [afterP.seven,if_neg (by rw [wants] at demand;rw [demand];decide)] at exit
      simp at exit
    obtain ⟨asked,keep⟩ := Bool.and_eq_true_iff.mp arc
    refine .inr (.inr (.inr ⟨asked,?_⟩))
    rcases Bool.or_eq_true_iff.mp keep with same|written
    · simpa only [wants,Invariant.items,leg.unchanged same] using demand
    · exact demand_kept init h leg written demand

theorem silver_walk (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (h : Announcement d root u a e s u n l ms env mid raw old post wire)
    (line : d.ordered.lookup e.date = some (e.code,note,"MC.E11",actor))
    (yes : e.announced = true) (notCat : actor ≠ "黑猫")
    (seat : a ∈ who) (walk : Trace a u x middle) (unchanged : Unchanged middle)
    (pc : x.pc = pcAt k) : PendingEnd x k := by
  have act : ActualStep s u n l ms := ⟨h.norm,h.legal,h.edge,h.sent⟩
  have base : Within root u := ⟨.extend h.pre act.edge,(announced h init.1).2.1,(announced h init.1).2.2⟩
  induction walk generalizing k with
  | nil =>
    obtain ⟨_,_,_,leg⟩ := act.transit init.1 h.pre
    exact .inl ⟨silver_begins dec h line yes leg pc,silver_head dec init h line yes notCat⟩
  | @next w y xs ys path hop ih =>
    have early := fun r m => unchanged r (List.mem_append_left ys m)
    have before := base.last init.1 (intact_origin dec init) seat path early
    have afterP := base.last init.1 (intact_origin dec init) seat (.next path hop) unchanged
    obtain ⟨_,_,_,norm,lab,ran,sent,_⟩ := hop.ran
    have step := ActualStep.mk norm lab ran sent
    obtain ⟨_,_,_,leg⟩ := step.transit init.1 before.prev
    exact silver_next init.1 before afterP step leg pc (ih early leg.pc)

end Joint.ModuleSupport.Origin.Incident
