import Protagonist.ModulePlacedAlien

/-! 从实际到达的 204 步取写入位。是否登记只由正常披露与“密钥”共同确定。 -/
namespace Joint.ModuleSupport.Delta.Announcement
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin Rule.Friendly Notice
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

theorem enabled (full : Complete program.schema mid)
    (hit : Trigger program.library (Rule.Source.view mid) env) :
    eval program.library (Rule.Source.view mid) env revealedKey = .ok (.b true) := by
  obtain ⟨_,run,typed⟩ := read_total (env := env) (e := Friendly.ninja) (ty := .bit)
    full closed310 rfl
  obtain ⟨b,rfl⟩ := typed_bit typed
  cases b
  · have req := hit.1
    unfold asks at req
    have normal : eval program.library (Rule.Source.view mid) env normalDisclosure = .ok (.b true) := by
      rw [normalDisclosure,both,Death.eval_cond req]
      simp only [if_true,no,eval.eq_4,run];rfl
    rw [revealedKey,both,Death.eval_cond normal,if_pos rfl,E.eq,eval.eq_5,hit.2,role,E.key,eval.eq_1];simp [Bind.bind,Except.bind,Binary.apply,Pure.pure,Except.pure]
  · have flag := (checked_both (checked_both (checked_both run).2).2).1
    obtain ⟨_,left,right⟩ := equal_values flag
    rw [hit.2] at left;cases left
    rw [role,E.key,eval.eq_1] at right
    have no : "忍者" = "密钥" := (V.key.inj (Except.ok.inj right)).2
    contradiction

theorem tested_true (actual : eval program.library snap env revealedKey = .ok (.b true)) :
    Trigger program.library snap env := by
  obtain ⟨test,roleAt⟩ := checked_both actual
  obtain ⟨_,left,right⟩ := equal_values roleAt
  rw [role,E.key,eval.eq_1] at right
  cases right
  exact ⟨(checked_both test).1,left⟩

theorem tail_fields : program.nodes.all fun n => n.key != "友好后段" ||
    (n.point == 204 && n.effect.pre.isEmpty &&
      Agree.containsWrite n.effect.patch "keyDays" (writesKey revealedKey)) := by decide +kernel

theorem recorded (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (pc : s.pc = pcAt "友好后段")
    (act : ActualStep s t n l ms) (h : FromStep s n l ms env mid raw old post wire) :
    n.node.point = 204 ∧ loopN t = loopN s ∧
    marked s t (Trigger program.library (Rule.Source.view (snapshot s)) env) := by
  obtain ⟨_,_,_,edge⟩ := act.transit init prev
  have here := same_pc (edge.pc.symm.trans pc)
  have shape := List.all_eq_true.mp tail_fields _ edge.mem
  simp only [here,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at shape
  obtain ⟨_,pre,put⟩ := h.before
  rw [shape.1.2] at pre
  cases pre
  have eq : snapshot s = mid := Except.ok.inj put
  subst mid
  have full := (Invariant.reachable_layout init prev).1
  obtain ⟨clock,fixed⟩ := time_usable h full (by rw [keyWrites,shape.1.1];decide)
  obtain ⟨_,read,next⟩ := patch_at h act.ran (Agree.containsWrite_mem shape.2)
  obtain ⟨_,test,typed⟩ := read_total (env := env) (e := revealedKey) (ty := .bit)
    full closed310 rfl
  obtain ⟨b,rfl⟩ := typed_bit typed
  have iff' : b = true ↔ Trigger program.library (Rule.Source.view (snapshot s)) env := by
    constructor
    · rintro rfl;exact tested_true test
    · intro yes; exact V.b.inj (Except.ok.inj (test.symm.trans (enabled full yes)))
  refine ⟨shape.1.1,?_,?_⟩
  · simp only [loopN,Invariant.nat,edge.unchanged (k:="loop") (List.all_eq_true.mp fixed _ (by decide))]
  · rw [← iff']
    exact marked_on clock test read next

end Joint.ModuleSupport.Delta.Announcement
