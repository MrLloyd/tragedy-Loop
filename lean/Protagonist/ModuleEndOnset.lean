import Protagonist.ModuleEndButterfly
import Protagonist.ModuleEndOCD

/-! 任一已结算轮末均保留同一首盘的入边和到当前查询的真实后缀，
    从而能同时追查阶段之前的记录和实际 80 号点的发送。 -/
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



variable {j : Lean.Json}

def Arrived (root t : State) (a : String) (e : Section) (u : State) :=
  Reach Round.program u t ∧ e.start.changed = true ∧
    ∃ s pre tail, Reach Round.program root s ∧ Hop a s u (pre ++ e.start :: tail)

theorem located_end {q : Query} {v : Joint.View}
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (safe : Intact root)
    (mem : e ∈ (observed t q v).ends) :
    (e.exit = none ∧ e.has "失败" = false) ∨
    ∃ u env raw old, Arrived root t v.seat e u ∧ AtEnd root v.seat e u env raw old := by
  have valid : e ∈ sections (fun r => r.changed && r.post.phase == "轮末")
      (records {} 0 (visible t v.seat)) := by
    unfold observed at mem
    split at mem
    · contradiction
    · exact mem
  have now : e.start.changed = true ∧ e.start.post.phase = "轮末" := by
    obtain ⟨_,_,_,_,test,eq⟩ := (sections_iff _ _ _).mp valid
    rw [eq]
    exact ⟨(Bool.and_eq_true_iff.mp test).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).2⟩
  obtain ⟨s,u,x,pre,tail,middle,late,h,seen,_⟩ := changed_section init reach safe valid now.1
  rcases h.reports init safe now.1 now.2 with skip|⟨pc,_,_,hop,all⟩
  · exact .inl skip
  have after : Reach Round.program x t := by
    rcases h.ending with ⟨_,_,eq⟩|⟨_,_,_,_,step,rest,_⟩
    · rw [eq];exact .initial
    · obtain ⟨_,edge⟩ := step.real
      exact StartRound.follow (.extend .initial edge) rest
  have reached : Arrived root t v.seat e u :=
    ⟨StartRound.follow h.walk.reach after,now.1,s,pre,tail,h.pre,h.entry⟩
  have here := h.after
  have seat := h.seat
  have post := seen.after
  clear h
  obtain ⟨l,n,_,_,_,ms,tr,norm,legal,sent,rfl⟩ := hop.used init here
  have eq := same_pc (tr.pc.symm.trans pc)
  have known := List.all_eq_true.mp end_nodes _ tr.mem
  have point := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp known).1).2
  simp only [eq,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at point
  obtain ⟨env,mid,raw,old,_,_,h⟩ := from_step init here norm legal sent
  have read := h.read
  obtain ⟨_,w,put⟩ := h.before
  rw [List.isEmpty_iff.mp point.1.2] at w
  cases w
  change Except.ok (snapshot u) = _ at put
  cases put
  rw [point.1.1.1,sameE_eq point.2] at read
  refine Or.inr ⟨_,_,_,_,reached,here,pc,seat,post,read,h.decoded,?_⟩
  intro m kind
  have relevant : Action.relevant m = true := by
    rcases kind with k|k <;> rw [Action.relevant,k] <;> rfl
  rw [← (Action.published h.decoded h.publish h.published v.seat).1,← projected_iff (s:=u) relevant]
  constructor
  · rintro ⟨x,body,rfl⟩
    exact ⟨x,(all x kind).mp body,rfl⟩
  · rintro ⟨x,body,rfl⟩
    exact ⟨x,(all x kind).mpr body,rfl⟩


end Joint.ModuleSupport.Delta
