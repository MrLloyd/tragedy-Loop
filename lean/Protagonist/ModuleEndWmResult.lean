import Protagonist.ModuleEndWmReset

/-! WM.R5 的历史存在量词以本轮复原为起点，到 80 前截止。
    已见轮末入口本身及之后的任何消息都不会被回填为较早的上升。 -/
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


namespace Rising
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}

open Rule.Friendly Rule.Round


def remembered (a : String) (s : State) :=
  flagged s = true ↔ ∃ b ∈ records {} 0 (Joint.visible s a), higher b ∧ b.prior.cycle = loopN s

theorem remembered_at (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (wm : r.m = "WM") (seat : a ∈ who) (reach : Reach program root u)
    (pc : u.pc = pcAt "轮末") : remembered a u := by
  have safe := intact_origin dec init
  apply Prior.in_window init.1 reach pc (by decide)
  · intro s t n l ms prev act key _ time _
    obtain ⟨_,_,_,leg⟩ := act.transit init.1 prev
    obtain ⟨flag,meter⟩ := reset dec init prev wm act key
    rw [remembered,flag,act.rows]
    constructor
    · intro impossible; contradiction
    · rintro ⟨b,mem,up,whenAt⟩
      rcases List.mem_append.mp mem with before|fresh
      · have less := early init.1 safe prev seat (leg.pc.trans (congrArg pcAt key)) (by decide) before up
        exact False.elim (Nat.ne_of_lt less (whenAt.trans time))
      · have no := (parse_step init.1 prev safe seat act).mp ⟨_,fresh,up⟩
        exact False.elim (Nat.ne_of_lt no meter.symm)
  · intro s t n l ms prev act off _ time ih
    have relation := regular dec init prev wm act off
    rw [remembered] at ih
    rw [Edge,ih,←parse_step init.1 prev safe seat act] at relation
    rw [remembered,act.rows,relation]
    constructor
    · rintro (⟨b,m,y,z⟩|⟨b,m,y⟩)
      · exact ⟨b,List.mem_append_left _ m,y,z.trans time.symm⟩
      · exact ⟨b,List.mem_append_right _ m,y,Prior.same_time init.1 safe seat prev act time m⟩
    · rintro ⟨b,m,y,z⟩
      rcases List.mem_append.mp m with before|fresh
      · exact .inl ⟨_,before,y,z.trans time⟩
      · exact .inr ⟨_,fresh,y⟩

theorem at_entry (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (arr : Arrived root t vis.seat e u) (other : q.header.m ≠ "FS") (up : higher b) :
    (b ∈ (observed t q vis).notifications ∧ b.index < e.start.index) ↔
      b ∈ records {} 0 (Joint.visible u vis.seat) := by
  obtain ⟨post,change,s,front,back,reach,hop⟩ := arr
  have inside : e.start ∈ front ++ e.start :: back := by simp
  obtain ⟨n,l,ms,norm,lab,ran,sent,shape⟩ := hop.ran
  have step : ActualStep s u n l ms := ⟨norm,lab,ran,sent⟩
  have missing : b ∉ slice s vis.seat ms := by
    intro hit
    obtain ⟨_,g,out,leg⟩ := step.transit init.1 reach
    have flat := List.all_eq_true.mp (List.all_eq_true.mp flat_on_entry _ leg.mem) (g,out) leg.entry
    rw [leg.jump h.pc,fixed_on,List.contains_iff_mem.mpr (by decide),Bool.not_true,Bool.false_or] at flat
    have diff := (parse_step init.1 reach (intact_origin dec init) h.seat step).mp ⟨_,hit,up⟩
    rw [gauge,gauge,leg.unchanged flat] at diff;exact Nat.lt_irrefl _ diff
  rw [shape] at inside
  have atEnd : e.start ∈ records {} 0 (Joint.visible u vis.seat) :=
    step.rows vis.seat ▸ List.mem_append_right _ inside
  have top := (index_range atEnd).2
  rw [Nat.zero_add] at top
  have raw : (observed t q vis).notifications =
      (records {} 0 (Joint.visible t vis.seat)).filter relevant := by simp [observed,other,extract]
  rw [raw]
  constructor
  · rintro ⟨mem,earlier⟩
    exact (records_before post vis.seat (Nat.lt_trans earlier top)).mp (List.mem_filter.mp mem).1
  · intro mem
    have left := (index_range mem).2
    rw [Nat.zero_add] at left
    refine ⟨List.mem_filter.mpr ⟨(records_before post vis.seat left).mpr mem,?_⟩,?_⟩
    · unfold higher at up
      simp [relevant,up]
    · rw [step.rows] at mem
      have old := (index_range ((List.mem_append.mp mem).resolve_right missing)).2
      rw [Nat.zero_add] at old
      exact Nat.lt_of_lt_of_le old (index_range inside).1

theorem complete (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (arr : Arrived root t vis.seat e u) (other : q.header.m ≠ "FS") (wm : r.m = "WM") :
    Matches u (observed t q vis) r g d e "WM.R5" := by
  refine match_public (b:=(observed t q vis).notifications.any (fun r =>
    r.prior.cycle == e.start.post.cycle && r.index < e.start.index && r.post.meter > r.prior.meter)) rfl rfl ?_
  have same (k) (mem : k ∈ needed) : (Rule.Progress.view 80 u).now.lookup k = u.now.lookup k := by
    have checked : needed.all (fun k => (grant program.schema 80 .now k).isSome) := by decide +kernel
    obtain ⟨_,can⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp checked k mem)
    exact window can
  have test : testsFor "WM.R5" = [f "raises"] := by rw [literals];rfl
  have input := (get_start dec init h.reach wm same).history
  have journal := remembered_at dec init wm h.seat h.reach h.pc
  rw [remembered] at journal
  rw [hit_bool test (field_now input),journal,List.any_eq_true]
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,h.cycle dec init]
  constructor
  · rintro ⟨b,mem,up,time⟩
    obtain ⟨hit,lt⟩ := (at_entry h dec init arr other up).mpr mem
    exact ⟨b,hit,⟨time,lt⟩,up⟩
  · rintro ⟨b,m,⟨time,lt⟩,up⟩
    exact ⟨b,(at_entry h dec init arr other up).mp ⟨m,lt⟩,up,time⟩

end Rising

end Joint.ModuleSupport.Delta
