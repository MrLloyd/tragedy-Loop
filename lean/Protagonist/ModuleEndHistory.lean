import Protagonist.ModuleEndJournal

/-! 轮末之后同轮不会再走 301。下一轮及以后即使有同名事件也不会
    增补这一轮的发生史。故完整后缀上的 happened 与 80 的 inLoop 对应。 -/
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

def closedKeys := endingKeys ++ ["决战准备","答题","判定","整组推理"]

def afterEnd (n : Node) := !closedKeys.contains n.key || (n.point != 301 &&
    n.effect.exits.all fun q => match target q.2 with
      | .jump k => closedKeys.contains k || (n.key == "分流" && ["商议","手下初区"].contains k)
      | _ => true)

theorem closed_arcs : Round.program.nodes.all afterEnd := by decide +kernel

def ClosedAt (t : State) := ∀ k, t.pc = pcAt k → k ∈ closedKeys

theorem mono (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root u) (rest : Reach Round.program u t) :
    loopN u ≤ loopN t := by
  induction rest with
  | initial => exact Nat.le_refl _
  | extend before last le =>
    obtain ⟨n,_,_,_,tr⟩ := transit Invariant.installed_verify init (follow prev before) last
    exact Nat.le_trans le (tr.loop_advance (Invariant.reachable_layout init (follow prev before)).1).1

theorem suffix (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (safe : Intact root) (auth : a ∈ who)
    (prev : Reach Round.program root u) (pc : u.pc = pcAt "轮末")
    (rest : Reach Round.program u t) :
    (loopN u < loopN t ∨ ClosedAt t) ∧
    (Occurs (records {} 0 (visible t a)) (loopN u) title ↔
     Occurs (records {} 0 (visible u a)) (loopN u) title) := by
  induction rest with
  | initial =>
    refine ⟨.inr (fun k eq => ?_),Iff.rfl⟩
    rw [same_pc (eq.symm.trans pc)];decide
  | @extend s t l rest edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    have reach := follow prev rest
    obtain ⟨_,g,out,leg⟩ := act.transit init reach
    have step := leg.loop_advance (Invariant.reachable_layout init reach).1
    have rule (cl : ClosedAt s) : n.node.point ≠ 301 ∧ n.node.effect.exits.all (fun q => match target q.2 with
        | .jump k => closedKeys.contains k || (n.node.key == "分流" && ["商议","手下初区"].contains k)
        | _ => true) := by
      have h := List.all_eq_true.mp closed_arcs _ leg.mem
      rw [afterEnd,List.contains_iff_mem.mpr (cl _ leg.pc),Bool.not_true,Bool.false_or,
        Bool.and_eq_true,bne_iff_ne] at h
      exact h
    constructor
    · by_cases next : loopN u < loopN t
      · exact .inl next
      have closed := ih.1.resolve_left (fun later => next (Nat.lt_of_lt_of_le later step.1))
      right
      intro k found
      have branch := List.all_eq_true.mp (rule closed).2 (g,out) leg.entry
      rw [leg.jump found] at branch
      simp only [Bool.or_eq_true,List.contains_iff_mem,Bool.and_eq_true,beq_iff_eq] at branch
      rcases branch with ok|⟨split,route⟩
      · exact ok
      have jump : t.pc = pcAt "商议" ∨ t.pc = pcAt "手下初区" := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at route
        rcases route with rfl|rfl <;> simp [found]
      have prior := mono init prev rest
      exact False.elim (next (Nat.lt_of_le_of_lt prior (step.2.2 (leg.pc.trans (congrArg pcAt split)) jump)))
    · rw [← ih.2,act.rows]
      simp only [Occurs,List.mem_append,or_and_right,exists_or]
      apply or_iff_left
      rintro ⟨b,mem,kind,time,_⟩
      rcases ih.1 with later|closed
      · obtain ⟨_,_,_,_,_,_,h⟩ := from_step init reach act.norm act.lab act.sent
        rw [h.event_prior init reach mem kind] at time
        have here := (received_time init (Finale.initial_control init).1 reach auth safe).1
        have eq : loopN s = loopN u := by rw [loopN,Invariant.nat,here];exact time
        rw [eq] at later
        exact (Nat.lt_irrefl _) later
      · exact (rule closed).1 (event_point init reach act mem kind)

theorem happened {titles : List String} (other : q.header.m ≠ "FS") :
    (observed t q vis).happened cycle titles = true ↔
      ∃ title ∈ titles, Occurs (records {} 0 (visible t vis.seat)) cycle title := by
  have shape : (observed t q vis).events =
      sections (·.kind == "事件") (records {} 0 (visible t vis.seat)) := by
    simp [observed,other,extract]
  simp only [Context.happened,shape,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,
    Section.announced,Section.code]
  constructor
  · rintro ⟨z,mem,⟨time,yes⟩,label⟩
    obtain ⟨_,r,_,eq,test,rfl⟩ := (sections_iff _ _ _).mp mem
    exact ⟨_,label,r,by rw [eq];simp,beq_iff_eq.mp test,time,rfl,yes⟩
  · rintro ⟨title,inSet,r,mem,kind,time,name,yes⟩
    obtain ⟨pre,tail,eq⟩ := List.append_of_mem mem
    exact ⟨_,(sections_iff _ _ _).mpr ⟨_,r,_,eq,beq_iff_eq.mpr kind,rfl⟩,⟨time,yes⟩,name.symm ▸ inSet⟩

theorem at_end (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (rest : Reach Round.program u t)
    (other : q.header.m ≠ "FS") (titles : List String) :
    (observed t q vis).happened e.start.post.cycle titles = true ↔
      ∃ title ∈ titles, Entry d u title := by
  rw [h.cycle dec init,happened other]
  have story := journal dec init h.seat h.reach h.pc (by decide)
  exact exists_congr fun title => and_congr_right fun _ =>
    (suffix init.1 (intact_origin dec init) h.seat h.reach h.pc rest).2.trans (story title)

end HistoryAt

end Joint.ModuleSupport.Delta
