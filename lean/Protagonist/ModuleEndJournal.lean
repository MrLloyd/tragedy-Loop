import Protagonist.ModuleEndDelivered

/-! 从每一轮真实复原的空 inLoop 开始，沿同轮任意多步（含空步）同步。
    分流到下一轮时，所有既有状态上报的循环号均严格较小。 -/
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


namespace HistoryAt
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}

def recordedAt (n : Node) := n.point == 301 || Tagged.allowed n.point "失败" ||
    Tagged.allowed n.point "主人公死亡" || Tagged.allowed n.point "揭示"

def studied (b : Read) := b.kind ∈ ["事件","失败","主人公死亡","揭示"]

theorem noted (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s) (act : ActualStep s t n l ms)
    (mem : b ∈ slice s a ms) (kind : studied b) : recordedAt n.node := by
  obtain ⟨_,_,_,_,_,_,step⟩ := from_step init prev act.norm act.lab act.sent
  have tag : Action.relevant b.msg = true := by
    simp only [studied,List.mem_cons,List.not_mem_nil,or_false,Read.kind] at kind
    rcases kind with k|k|k|k <;> rw [Action.relevant,k] <;> rfl
  have ok := (Tagged.receipt init prev step mem tag).1
  simp only [studied,List.mem_cons,List.not_mem_nil,or_false] at kind
  rcases kind with k|k|k|k
  · simp [recordedAt,event_point init prev act mem k]
  all_goals rw [k] at ok; simp [recordedAt,ok]

theorem initial_silent : Round.program.nodes.all fun n => !recordedAt n ||
    (n.key != "复原" && n.effect.exits.all fun q =>
       match target q.2 with | .jump k => !startKeys.contains k | _ => true) := by decide +kernel

theorem early (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (safe : Intact root) (reach : Reach Round.program root t) (auth : a ∈ who)
    (pc : t.pc = pcAt k) (early : k ∈ startKeys)
    (mem : b ∈ records {} 0 (visible t a)) (kind : studied b) :
    b.prior.cycle < loopN t := by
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
    have past := (List.mem_append.mp mem).resolve_right (by
      intro fresh
      have ok := List.all_eq_true.mp initial_silent _ e.mem
      rw [noted init prev act fresh kind,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
      have valid := List.all_eq_true.mp ok.2 (g,out) e.entry
      rw [e.jump pc] at valid
      simp [early] at valid)
    have advance := e.loop_advance (Invariant.reachable_layout init prev).1
    rcases before.2 with old|⟨split,route⟩
    · exact Nat.lt_of_lt_of_le (ih e.pc old past) advance.1
    have jump : t.pc = pcAt "商议" ∨ t.pc = pcAt "手下初区" := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at route
      rcases route with rfl|rfl <;> simp [pc]
    exact Nat.lt_of_le_of_lt (cycle_seen init safe prev auth past)
      (advance.2.2 (e.pc.trans (congrArg pcAt split)) jump)

theorem cleared (h : During root a t s u pre b tail xs)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (seat : a ∈ who) :
    Journal d u a := by
  obtain ⟨n,l,ms,act,_,_,key,point,_⟩ := source init.1 h.prev (intact_origin dec init) h.step h.ok
  obtain ⟨_,_,_,leg⟩ := act.transit init.1 h.prev
  have ok := List.all_eq_true.mp occurrence_nodes _ leg.mem
  simp only [point,show (6 == 301) = false from rfl,key,beq_self_eq_true,↓reduceIte,Bool.false_eq_true] at ok
  have empty : u.now.lookup "inLoop" = some (.many .seq .nat []) := Rule.Event.Evidence.cleared act.ran ok
  intro title
  constructor
  · rintro ⟨read,mem,kind,time,_⟩
    rw [act.rows] at mem
    have past := (List.mem_append.mp mem).resolve_right
      (fun m => (by decide : 6 ≠ 301) (point.symm.trans (event_point init.1 h.prev act m kind)))
    have less := early init.1 (intact_origin dec init) h.prev seat h.beginAt (by decide) past
      (by simp [studied,kind])
    exact False.elim ((Nat.ne_of_lt less) (time.trans (h.course.cycle.symm.trans h.cycle.symm)))
  · rintro ⟨num,seen,_⟩
    rw [Stored,Invariant.items,empty] at seen
    contradiction

theorem journal (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ who) (reach : Reach Round.program root t) (pc : t.pc = pcAt k)
    (late : k ∉ StartRound.outside) : Journal d t a := by
  obtain ⟨s,u,pre,b,tail,xs,h⟩ := during init.1 (intact_origin dec init) seat reach pc late
  obtain ⟨_,edge⟩ := h.step.real
  have start := cleared h dec init seat
  have prev := Reach.extend h.prev edge
  have course := h.course
  clear h edge reach pc
  induction course with
  | nil => exact start
  | next prior hop inside time ih =>
    obtain ⟨n,l,ms,norm,lab,ran,sent,_⟩ := hop.ran
    have act : ActualStep _ _ n l ms := ⟨norm,lab,ran,sent⟩
    have known := prior.trace.after prev
    obtain ⟨_,_,_,leg⟩ := act.transit init.1 known
    obtain ⟨k,old,late⟩ := inside
    apply journal_step dec init seat known act _ time ih
    intro bad
    apply late
    rw [same_pc (old.symm.trans leg.pc),bad];decide

end HistoryAt

end Joint.ModuleSupport.Delta
