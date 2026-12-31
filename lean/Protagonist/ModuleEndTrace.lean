import Protagonist.ModuleEndKeys

/-! 真实轮末任意前缀只有两种情形。尚未走 80 时没有出口或失败公告。
    走过 80 后，正文中的全部揭示、失败恰好就是该整步本席公开列。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Progress Rule.Space.Cost Origin
set_option maxRecDepth 19000
set_option maxHeartbeats 1500000

variable {j : Lean.Json} {a : String} {root s t u x : State}
  {xs ys pre tail middle late : List Read} {r : Read} {e : Section}

theorem Trace.final_reports (path : Trace a u x xs)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root u) (safe : Intact root) (seat : a ∈ who)
    (atEnd : (Received u a).phase = "轮末") (keep : Unchanged xs) :
    (u = x ∧ xs = []) ∨
      (x.pc ≠ pcAt "轮末" ∧ ∃ y first, Hop a u y first ∧
        ∀ r, EndReport r → (r ∈ xs ↔ r ∈ first)) := by
  induction path with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @next v t ys zs path hop ih =>
    have before : Unchanged ys := fun _ h => keep _ (List.mem_append_left _ h)
    have here := path.after reach
    have last : v.now.lookup "phase" = some (.key "文本" "轮末") := by
      rw [panel_phase init here seat safe,path.chain.same before,atEnd]
    refine .inr ⟨hop.no_back init here last,?_⟩
    rcases ih before with ⟨rfl,rfl⟩|⟨apart,y,rows,first,all⟩
    · exact ⟨_,_,hop,fun _ _ => by simp⟩
    refine ⟨_,_,first,fun r kind => ?_⟩
    rw [List.mem_append,all r kind]
    exact or_iff_left (fun h => apart ((hop.report init here h kind).2 last))

theorem Hop.empty_report (hop : Hop a s t xs)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (safe : Intact root)
    (mem : r ∈ xs) (ch : r.changed = true) :
    ∀ y ∈ xs, ¬EndReport y := fun _ m kind =>
  hop.distinct init reach safe mem ch (hop.report init reach m kind).1

theorem Ending.silent_end (last : Ending a t x late e.exit)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root x) (safe : Intact root) :
    ∀ y ∈ late, ¬EndReport y := by
  rcases last with ⟨_,rfl,_⟩|⟨r,_,_,_,hop,_,_,ch,_⟩
  · simp
  exact fun y m => hop.empty_report init reach safe (r:=r) (by simp) ch y
    (List.mem_append_left _ m)

theorem Hop.at_eighty (hop : Hop a u t xs)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root u) (pc : u.pc = pcAt "轮末") :
    t.now.lookup "phase" = u.now.lookup "phase" := by
  obtain ⟨_,_,_,_,_,_,tr,_⟩ := hop.used init reach
  have eq := same_pc (tr.pc.symm.trans pc)
  have known := List.all_eq_true.mp end_nodes _ tr.mem
  have right := (Bool.and_eq_true_iff.mp known).1
  have point := (Bool.and_eq_true_iff.mp right).2
  simp only [eq,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at point
  exact tr.unchanged point.1.1.2

theorem PhaseSection.reports (h : PhaseSection root t a e s u x pre tail middle late)
    (init : Flow.beginGame Round.program Round.extra j = .ok root) (safe : Intact root)
    (changed : e.start.changed = true) (endNow : e.start.post.phase = "轮末") :
    (e.exit = none ∧ e.has "失败" = false) ∨
    (u.pc = pcAt "轮末" ∧ ∃ y xs, Hop a u y xs ∧
      ∀ r, EndReport r → (r ∈ e.body ↔ r ∈ xs)) := by
  have member : e.start ∈ pre ++ e.start :: tail := by simp
  have panel := (h.entry.panel init h.pre safe member (h.entry.changed member changed)).2
  have mark : (Received u a).phase = "轮末" := by rw [← panel.after,endNow]
  have now : u.now.lookup "phase" = some (.key "文本" "轮末") := by
    rw [panel_phase init h.after h.seat safe,mark]
  have diff := h.entry.distinct init h.pre safe member changed
  have remain : Unchanged middle := by
    intro r m
    exact h.stable _ (by rw [h.body];exact List.mem_append_left _ (List.mem_append_right _ m))
  have same (r : Read) (kind : EndReport r) : r ∈ e.body ↔ r ∈ middle := by
    have before : r ∉ tail := fun m => h.entry.empty_report init h.pre safe member changed r
      (List.mem_append_right _ (List.mem_cons_of_mem _ m)) kind
    have later : r ∉ late := fun m => h.ending.silent_end init h.endAt safe _ m kind
    simp [h.body,before,later]
  rcases h.walk.final_reports init h.after safe h.seat mark remain with ⟨rfl,none⟩|⟨_,y,rows,hop,all⟩
  · left
    constructor
    · rcases h.ending with ⟨empty,_⟩|⟨r,y,_,_,out,_,_,ch,_⟩
      · exact empty
      obtain ⟨_,_,_,_,_,_,tr,_⟩ := out.used init h.after
      have pc := h.entry.entering init h.pre diff now tr.pc
      exact False.elim (out.distinct init h.after safe (r:=r) (by simp) ch
        (out.at_eighty init h.after pc))
    · rw [Section.has,List.any_eq_false]
      intro r m
      intro eq
      have impossible := (same r (.inr (beq_iff_eq.mp eq))).mp m
      rw [none] at impossible
      contradiction
  · obtain ⟨_,_,_,_,_,_,tr,_⟩ := hop.used init h.after
    exact .inr ⟨h.entry.entering init h.pre diff now tr.pc,_,_,hop,
      fun r kind => (same _ kind).trans (all _ kind)⟩

theorem end_section {q : Query} {v : Joint.View}
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (safe : Intact root)
    (mem : e ∈ (observed t q v).ends) :
    (e.exit = none ∧ e.has "失败" = false) ∨
    ∃ u y xs, Reach Round.program root u ∧ u.pc = pcAt "轮末" ∧ v.seat ∈ who ∧
      e.start.post = Received u v.seat ∧ Hop v.seat u y xs ∧
      ∀ r, EndReport r → (r ∈ e.body ↔ r ∈ xs) := by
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
  · exact .inr ⟨_,_,_,h.after,pc,h.seat,seen.after,hop,all⟩

end Joint.ModuleSupport.Delta
