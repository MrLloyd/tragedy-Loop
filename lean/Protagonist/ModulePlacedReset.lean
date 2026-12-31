import Protagonist.ModulePlacedPath

/-! 读取密钥揭示时刻的轮次上界；每轮开局时当前轮尚无任何揭示。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost
  Rule.Deal.Evidence Rule.Progress Rule.Round SlotRelation CastStage Rule.Event.Evidence
set_option maxRecDepth 26000
set_option maxHeartbeats 2500000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {r : Read} {e : Row} {guard : E} {out : Machine.Exit}

structure ActualStep (s t : State) (n : Normal) (l : Label) (ms : List Message) : Prop where
  norm : normalize program s = .ok (some n)
  lab : l ∈ n.labels
  ran : execute program s n l = .ok t
  sent : EffectSupport.published s n l.values = .ok ms

theorem ActualStep.edge (h : ActualStep s t n l ms) : step program s l = .ok t :=
  edge_iff.mpr ⟨n,h.norm,h.lab,h.ran⟩

theorem ActualStep.rows (h : ActualStep s t n l ms) (a : String) :
    records {} 0 (visible t a) = records {} 0 (visible s a) ++ slice s a ms := by
  obtain ⟨xs,read,delta⟩ := record_delta h.ran a
  rw [h.sent] at read;cases read
  exact delta

theorem ActualStep.transit (h : ActualStep s t n l ms)
    (init : Flow.beginGame program extra j = .ok root) (prev : Reach program root s) :
    ∃ env g out, Transit s t l n env g out := transit_norm init prev h.norm h.lab h.ran

theorem advance_step (edge : step program s l = .ok t) :
    ∃ n ms, ActualStep s t n l ms := by
  obtain ⟨n,norm,lab,ran⟩ := edge_iff.mp edge
  obtain ⟨ms,sent,_⟩ := EffectSupport.delta ran
  exact ⟨n,ms,norm,lab,ran,sent⟩

theorem ActualStep.quiet (h : ActualStep s t n l ms)
    (init : Flow.beginGame program extra j = .ok root) (prev : Reach program root s)
    (silent : Tagged.allowed n.node.point "揭示" ≠ true)
    (mem : r ∈ slice s a ms) : r.kind ≠ "揭示" := by
  obtain ⟨_,_,_,_,_,_,step⟩ := Origin.from_step init prev h.norm h.lab h.sent
  intro label
  have active : Action.relevant r.msg = true := by
    unfold Read.kind at label
    rw [Action.relevant,label];rfl
  have possible := (Tagged.receipt init prev step mem active).1
  rw [label] at possible
  exact silent possible

theorem cycle_seen (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (reach : Reach program root t) (auth : a ∈ who)
    (mem : r ∈ records {} 0 (visible t a)) : r.prior.cycle ≤ loopN t := by
  induction reach with
  | initial => simp [visible,(Finale.initial_control init).1,records] at mem
  | @extend s t l prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨_,_,_,e⟩ := act.transit init prev
    have next := Reach.extend prev edge
    have monotone := (e.loop_advance (Invariant.reachable_layout init prev).1).1
    rw [act.rows] at mem
    rcases List.mem_append.mp mem with earlier|fresh
    · exact Nat.le_trans (ih earlier) monotone
    have clk := received_time init (Finale.initial_control init).1 prev auth safe
    obtain ⟨_,_,_,_,_,_,h⟩ := Origin.from_step init prev act.norm act.lab act.sent
    rcases (step_clock init prev act.norm act.lab h auth safe _ clk).2 _ _ fresh with old | new
    · rw [old]
      have v : loopN s = (Received s a).cycle := by rw [loopN,Invariant.nat,clk.1]
      exact v ▸ monotone
    · have later := received_time init (Finale.initial_control init).1 next auth safe
      rw [loopN,Invariant.nat,later.1]
      rw [h.recorded act.ran,Received,visible_record,List.foldl_append,new]
      exact Nat.le_refl _

theorem early_reveal (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (reach : Reach program root t) (auth : a ∈ who)
    {k} (pc : t.pc = pcAt k) (early : k ∈ startKeys)
    (mem : r ∈ records {} 0 (visible t a)) (revealed : r.kind = "揭示") :
    r.prior.cycle < loopN t := by
  induction reach generalizing k with
  | initial => simp [visible,(Finale.initial_control init).1,records] at mem
  | @extend s t l prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨env,g,out,e⟩ := act.transit init prev
    have checked := List.all_eq_true.mp (List.all_eq_true.mp key_routes _ e.mem) (g,out) e.entry
    rw [e.jump pc] at checked
    have before := (Bool.and_eq_true_iff.mp checked).1
    simp only [List.contains_iff_mem.mpr early,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,beq_iff_eq,List.contains_iff_mem] at before
    rw [act.rows] at mem
    have earlyMsg := (List.mem_append.mp mem).resolve_right
      (fun h => act.quiet init prev before.1 h revealed)
    have advance := e.loop_advance (Invariant.reachable_layout init prev).1
    rcases before.2 with old|⟨split,route⟩
    · exact Nat.lt_of_lt_of_le (ih e.pc old earlyMsg) advance.1
    have jump : t.pc = pcAt "商议" ∨ t.pc = pcAt "手下初区" := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at route
      rcases route with rfl|rfl <;> simp [pc]
    exact Nat.lt_of_le_of_lt (cycle_seen init safe prev auth earlyMsg)
      (advance.2.2 (e.pc.trans (congrArg pcAt split)) jump)

theorem empty_dates (act : ActualStep s t n l ms) (clear : resetKeys n.node) :
    Invariant.items t.now "keyDays" = [] := by
  simp only [resetKeys,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,List.contains_iff_mem] at clear
  obtain ⟨env,v,e,read⟩ := pre_lookup act.ran (Agree.containsWrite_mem clear.1.2) (by simpa using clear.2)
  have link : Linked program.library "G5.清密钥" "_单位" (.empty .seq .nat) := ⟨_,_,rfl,rfl,rfl⟩
  rw [unit_call link,E.empty,eval.eq_1] at e
  cases e
  rw [Invariant.items,read]

end Joint.ModuleSupport.Delta
