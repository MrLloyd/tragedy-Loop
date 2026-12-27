import Proof.Domain
namespace Forward

theorem active_progress_iff (s : State) (pc : s.now.pc = .active) :
    (∃ l t, step s l = .ok t) ↔ ∃ i, roundInstruction s = .ok i := by
  cases h : roundInstruction s with
  | ok i =>
    exact ⟨fun _ => ⟨_,rfl⟩,fun _ => generated_progress s i.instruction
      (by simp only [instruction,pc,h,Except.map]) i.openDomain⟩
  | error e =>
    have dead := (deadlock_iff_error s (by simp [outcome,pc])).mpr
      ⟨e,by simp only [instruction,pc,h,Except.map]⟩
    simp [dead]

theorem movement_domain (c : Config) (b : Board) (lim : Limits) (ms : List Move) :
    movementOptions c b lim ms ≠ [] ↔ compatible ms = true := by
  have choices (xs : List String) : (if xs.isEmpty then [none] else xs.map some) ≠ [] := by
    cases xs <;> simp
  cases h : compatible ms with
  | false => simp [movementOptions,h]
  | true =>
    simp only [movementOptions,h,Bool.not_true,Bool.false_eq_true,if_false,iff_true]
    have nonempty (xs : List String) (k : Option String → Movement) :
        ((if xs.isEmpty then [none] else xs.map some).map k) ≠ [] := by
      obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ (choices xs)
      exact List.ne_nil_of_mem (List.mem_map_of_mem m)
    apply nonempty

theorem submit_ready (c : Config) (p : Core) (f : Frozen) (post : Change → Change) :
    (∃ i, frames c p (.submit f) post = .ok i) ↔
    (∃ xs, Frame.execute c p.board p.limits p.used (.submit f) = .ok xs ∧ xs ≠ []) := by
  simp only [frames]
  cases Frame.execute c p.board p.limits p.used (.submit f) with
  | error => simp [Bind.bind,Except.bind]
  | ok xs =>
    cases xs with
    | nil => simp [Bind.bind,Except.bind,MonadExceptOf.throw,Except.error]
    | cons x xs =>
      refine ⟨fun _ => ⟨_,rfl,List.cons_ne_nil _ _⟩,fun _ => ?_⟩
      cases xs <;> exact ⟨_,rfl⟩

theorem execute_domain (c : Config) (p : Core) (f : Frozen) :
    (∃ xs, Frame.execute c p.board p.limits p.used (.submit f) = .ok xs ∧ xs ≠ []) ↔
      f.index ∉ p.used ∧ f.before = p.board ∧ compatible f.moves = true ∧
      ∃ changes, balances c p.board p.limits (bag f.requests) = .ok changes := by
  rw [← movement_domain c p.board p.limits f.moves]
  simp only [Frame.execute,commit,settle]
  split
  · rename_i h
    simp at h
    constructor
    · rintro ⟨_,he,_⟩
      cases he
    · rintro ⟨fresh,eq,_⟩
      exact False.elim (h.elim fresh (fun hn => hn eq.symm))
  · rename_i h
    simp at h
    rw [and_iff_right h.1,and_iff_right h.2.symm]
    generalize movementOptions c p.board p.limits f.moves = ms
    cases ms with
    | nil =>
      constructor
      · rintro ⟨_,he,_⟩; cases he
      · rintro ⟨bad,_⟩; exact False.elim (bad rfl)
    | cons m ms =>
      cases balances c p.board p.limits (bag f.requests) <;>
        simp [Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- 对任意轮内提交都给出双向条件，不假设可达、不要求 Inv。 -/
theorem submit_progress_iff (s : State) (pc : s.now.pc = .active) (f : Frozen) (fs : List Frame)
    (stack : s.now.stack = .submit f :: fs) :
    (∃ l t, step s l = .ok t) ↔
      f.index ∉ s.now.used ∧ f.before = s.now.board ∧ compatible f.moves = true ∧
      ∃ changes, balances s.config s.now.board s.now.limits (bag f.requests) = .ok changes := by
  rw [active_progress_iff s pc]
  simp only [roundInstruction,stack]
  rw [submit_ready,execute_domain]

theorem submit_with_references (s : State) (pc : s.now.pc = .active) (f : Frozen) (fs : List Frame)
    (stack : s.now.stack = .submit f :: fs) (refs : s.now.references s.log.length) :
    (∃ l t, step s l = .ok t) ↔ compatible f.moves = true ∧
      ∃ changes, balances s.config s.now.board s.now.limits (bag f.requests) = .ok changes := by
  have ok := refs.2.2.2 (.submit f) (by simp [stack])
  rw [submit_progress_iff s pc f fs stack,and_iff_right ok.2.1,and_iff_right ok.2.2]

theorem continuation_progress (s : State) (pc : s.now.pc = .active) (f : Frozen) (fs : List Frame)
    (stack : s.now.stack = .tail f :: fs ∨ s.now.stack = .resumeAt f :: fs ∨
      s.now.stack = .completed f :: fs) :
    ∃ l t, step s l = .ok t := by
  rw [active_progress_iff s pc]
  rcases stack with h | h | h <;> simp only [roundInstruction,h]
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · split <;> exact ⟨_,rfl⟩

theorem continuation_descent {s t : State} (edge : step s .auto = .ok t)
    (pc : s.now.pc = .active) (frame : Frame) (fs : List Frame)
    (stack : s.now.stack = frame :: fs)
    (kind : ∃ f, frame = .tail f ∨ frame = .resumeAt f ∨
      (frame = .completed f ∧ ∀ x, (Frame.resume false frame).1 ≠ [.run (.post x)])) :
    autoRank t < autoRank s := by
  let cut := s.now.lock.isSome || !s.now.demands.isEmpty
  let opening := s.now.phase == "轮初" && s.now.demands.isEmpty
  have lighter : stackWeight opening (Frame.resume cut frame).1 < Frame.weight opening frame := by
    obtain ⟨f,h|h|⟨h,_⟩⟩ := kind <;> subst frame
    · exact tail_decreases _ _ _
    · exact resume_decreases _ _ _
    · exact completed_decreases _ _ _
  have ne : (frame == job (.phase .dusk)) = false := by
    obtain ⟨f,h|h|⟨h,_⟩⟩ := kind <;> subst frame <;> rfl
  let p := {s.now with stack := fs}
  have ins : instruction s = .ok (.auto fun _ =>
      ((p.push (Frame.resume cut frame).1).record (Frame.resume cut frame).2,[])) := by
    simp only [instruction,pc]
    obtain ⟨f,h|h|⟨h,notOne⟩⟩ := kind <;> subst frame <;> simp only [roundInstruction,stack]
    · rfl
    · rfl
    · rfl
  obtain ⟨g,h,eq⟩ := auto_step_run edge
  rw [ins] at h
  cases h
  have sums (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  simp only [autoRank,eq,p,Core.push,Core.record,pc,stack,List.map_append,sums,
    List.any_append,List.map_cons,List.sum_cons,List.any_cons,ne,Bool.false_or]
  unfold opening stackWeight at lighter
  apply Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_right lighter _)
  split
  · rename_i enabled
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff] at enabled
    simp [enabled.1,enabled.2.2]
  · exact Nat.zero_le _

end Forward
