import Protagonist.ModuleTraceEnd

/-! 由同一条真实路径定位段首、正文各完整步和可选退出。
    同批尾、跨步正文和出口前缀不重不漏，最后展示盘等于截止点原盘。 -/
namespace Joint.ModuleSupport.Delta
open Rule Machine Origin
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

structure PhaseSection (root t : State) (a : String) (e : Section) (s u x : State)
    (prefixRows tail middle late : List Read) : Prop where
  pre : Reach Round.program root s
  entry : Hop a s u (prefixRows ++ e.start :: tail)
  walk : Trace a u x middle
  ending : Ending a t x late e.exit
  body : e.body = tail ++ middle ++ late
  stable : Unchanged e.body
  last : lastPanel e.start.post e.body = Received x a
  prior : e.start.prior = Received s a
  phase : (Received x a).phase = e.start.post.phase
  seat : a ∈ who

variable {j : Lean.Json} {a : String} {root s t u x : State}
  {pre tail middle late : List Read} {e : Section} {test : Read → Bool}

theorem PhaseSection.after (h : PhaseSection root t a e s u x pre tail middle late) :
    Reach Round.program root u := by
  obtain ⟨_,edge⟩ := h.entry.real
  exact .extend h.pre edge

theorem PhaseSection.endAt (h : PhaseSection root t a e s u x pre tail middle late) :
    Reach Round.program root x := h.walk.after h.after

theorem PhaseSection.sides (h : PhaseSection root t a e s u x pre tail middle late)
    (init : Flow.beginGame Round.program Round.extra j = .ok root) (safe : Intact root)
    (kind : e.start.kind = "盘面") : SeenPanel s u a e.start ∧ Silent pre ∧ Silent tail :=
  ⟨(h.entry.panel init h.pre safe (by simp) kind).2,h.entry.around init h.pre safe kind⟩

theorem PhaseSection.contiguous (h : PhaseSection root t a e s u x pre tail middle late) :
    Contiguous e.start.post e.body (Received x a) := by
  rw [h.body]
  exact (h.entry.chain.cut.2.append h.walk.chain).append h.ending.chain

theorem PhaseSection.phases (h : PhaseSection root t a e s u x pre tail middle late)
    {r : Read} (m : r ∈ e.body) :
    r.prior.phase = e.start.post.phase ∧ r.post.phase = e.start.post.phase :=
  h.contiguous.phase h.stable m

theorem PhaseSection.intermediate (h : PhaseSection root t a e s u x pre tail middle late)
    {v : State} {xs ys : List Read} (left : Trace a u v xs) (eq : middle = xs ++ ys) :
    (Received v a).phase = e.start.post.phase := by
  apply (h.entry.chain.cut.2.append left.chain).same
  intro r m
  apply h.stable
  rw [h.body,eq,← List.append_assoc]
  exact List.mem_append_left _ (List.mem_append_left _ m)

theorem phase_section (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (safe : Intact root)
    (mem : e ∈ sections test (records {} 0 (visible t a)))
    (entryOk : ∀ s u pre tail, Reach Round.program root s →
      Hop a s u (pre ++ e.start :: tail) → a ∈ who ∧ e.start.prior = Received s a ∧ Unchanged tail) :
    ∃ s u x pre tail middle late, PhaseSection root t a e s u x pre tail middle late := by
  have onset : ∃ first rest, records {} 0 (visible t a) = first ++ e.start :: rest ∧
      e.body = restBody rest ∧ e.exit = nextChange rest := by
    obtain ⟨first,r,rest,eq,_,rfl⟩ := (sections_iff _ _ _).mp mem
    exact ⟨first,rest,eq,rfl,rfl⟩
  obtain ⟨first,rest,eq,body,exit⟩ := onset
  obtain ⟨s,u,_,more,pre,tail,before,entry,path,_,restEq⟩ := (Trace.all init reach a).cut eq
  obtain ⟨seat,prior,stable⟩ := entryOk s u pre tail before.reach entry
  obtain ⟨_,edge⟩ := entry.real
  have place := Reach.extend before.reach edge
  obtain ⟨x,middle,late,walk,ending,current,ok⟩ := path.stop init place safe
  have same := past_suffix stable more
  rw [restEq,same.1,current,← List.append_assoc] at body
  rw [restEq,same.2] at exit
  have finish : Ending a t x late e.exit := exit.symm ▸ ending
  have chain : Contiguous e.start.post e.body (Received x a) := by
    rw [body]
    exact (entry.chain.cut.2.append walk.chain).append ending.chain
  have aligned : Unchanged e.body := by
    rw [body,List.append_assoc]
    exact List.forall_mem_append.mpr ⟨stable,ok⟩
  exact ⟨_,_,_,_,_,_,_,before.reach,entry,walk,finish,body,aligned,chain.last,prior,
    chain.same aligned,seat⟩

theorem changed_section (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (safe : Intact root)
    (mem : e ∈ sections test (records {} 0 (visible t a))) (changed : e.start.changed = true) :
    ∃ s u x pre tail middle late, PhaseSection root t a e s u x pre tail middle late ∧
      SeenPanel s u a e.start ∧ Silent pre ∧ Silent tail := by
  have mode : ∀ s u pre tail, Reach Round.program root s →
      Hop a s u (pre ++ e.start :: tail) → a ∈ who ∧ e.start.prior = Received s a ∧ Unchanged tail := by
    intro s u pre tail path hop
    have head : e.start ∈ pre ++ e.start :: tail := by simp
    have kind := hop.changed head changed
    have panel := hop.panel init path safe head kind
    refine ⟨panel.1,panel.2.before,?_⟩
    intro r m shift
    exact (hop.around init path safe kind).2 r m (hop.changed
      (List.mem_append_right _ (List.mem_cons_of_mem _ m)) shift)
  obtain ⟨s,u,x,pre,tail,middle,late,h⟩ := phase_section init reach safe mem mode
  exact ⟨_,_,_,_,_,_,_,h,h.sides init safe (h.entry.changed (by simp) changed)⟩

end Joint.ModuleSupport.Delta
