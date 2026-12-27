import Proof.Progress
namespace Forward

theorem auto_step_run {s t : State} (edge : step s .auto = .ok t) :
    ∃ f, instruction s = .ok (.auto f) ∧ t.now = (f ()).1 := by
  unfold step at edge
  cases h : instruction s with
  | error => simp [h,Bind.bind,Except.bind] at edge
  | ok i =>
    cases i <;> simp only [h,Bind.bind,Except.bind,Instruction.apply?,Pure.pure,Except.pure] at edge
    all_goals try contradiction
    cases edge
    exact ⟨_,rfl,rfl⟩

theorem restore_rank (s : State) (c : Config) (p : Core) :
    autoRank {s with now := (restore c p).1} = 13 := by rfl

theorem outside_descent {s t : State} (edge : step s .auto = .ok t) (off : s.now.pc ≠ .active) :
    autoRank t < autoRank s := by
  obtain ⟨f,h,eq⟩ := auto_step_run edge
  cases pc : s.now.pc with
  | active => contradiction
  | answer =>
    simp only [instruction,pc,Pure.pure,Except.pure,MonadExceptOf.throw] at h
    split at h <;> cases h
  | discuss =>
    simp only [instruction,pc,Pure.pure,Except.pure,MonadExceptOf.throw] at h
    split at h
    · cases h
    · cases h
      simp [autoRank,eq,pc,discuss]
  | before =>
    simp only [instruction,pc,Pure.pure,Except.pure,Except.ok.injEq,Instruction.auto.injEq] at h
    subst f
    split at eq
    · simp [autoRank,eq,pc]
    · unfold discussionStart at eq
      split at eq <;> simp [autoRank,eq,pc, *]
  | reset =>
    simp only [instruction,pc,Pure.pure,Except.pure,Except.ok.injEq,Instruction.auto.injEq] at h
    subst f
    have he : autoRank t = 13 := by
      conv => lhs; unfold autoRank; rw [eq]
      exact restore_rank t _ _
    rw [he]
    simp [autoRank,pc]
  | prepare =>
    simp only [instruction,pc,Pure.pure,Except.pure,Except.ok.injEq,Instruction.auto.injEq] at h
    subst f
    simp only [prepare] at eq
    split at eq <;> simp [autoRank,eq,pc,finish]
  | judge k r =>
    simp only [instruction,pc,Pure.pure,Except.pure,Except.ok.injEq,Instruction.auto.injEq] at h
    subst f
    simp only [judgment] at eq
    split at eq
    · simp [autoRank,eq,pc,finish]
    · split at eq <;> simp [autoRank,eq,pc,finish]
  | _ =>
    simp only [instruction,pc,Pure.pure,Except.pure] at h
    cases h

theorem pool_nonempty (a : String) (xs : List String) : (a::xs).eraseDups ≠ [] := by
  have loop (ys acc : List String) (h : acc ≠ []) : List.eraseDups.loop ys acc ≠ [] := by
    induction ys generalizing acc with
    | nil => simpa [List.eraseDups.loop]
    | cons a ys ih =>
      rw [List.eraseDups.loop]
      split
      · exact ih _ h
      · exact ih _ (List.cons_ne_nil _ _)
  simpa [List.eraseDups,List.eraseDups.loop] using loop xs [a] (by simp)

theorem prepare_answer_progress (c : Config) (p : Core) :
    (prepare c p).1.pc = .answer → unresolvedKeys c (prepare c p).1 ≠ [] := by
  simp only [prepare]
  split
  · simp [finish]
  · rename_i h
    obtain ⟨⟨x,y⟩,mem⟩ := List.exists_mem_of_ne_nil _ (show questionKeys c ≠ [] by simpa using h)
    simp [unresolvedKeys]
    exact ⟨x,y,mem⟩

theorem judge_answer_progress (c : Config) (p : Core) (k : Key) (r : String) :
    (judgment c p k r).1.pc = .answer → unresolvedKeys c (judgment c p k r).1 ≠ [] := by
  simp only [judgment]
  split
  · simp [finish]
  · split
    · simp [finish]
    · rename_i h
      simpa using h

theorem outside_progress (s : State) (off : s.now.pc ≠ .active)
    (question : s.now.pc = .answer → unresolvedKeys s.config s.now ≠ [])
    (live : outcome s.now = none) : ∃ l t, step s l = .ok t := by
  suffices ready : ∃ i, instruction s = .ok i ∧ i ≠ .terminal by
    obtain ⟨i,hi,ne⟩ := ready
    exact generated_progress s i hi ne
  cases pc : s.now.pc with
  | active => contradiction
  | finish => simp [outcome,pc] at live
  | answer =>
    have valid : ((unresolvedKeys s.config s.now).flatMap fun k =>
        ("平民" :: s.config.roles.map Identity.name).eraseDups.map (Value.answer k)) ≠ [] := by
      obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ (question pc)
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ (pool_nonempty "平民" (s.config.roles.map Identity.name))
      exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨r,hr,rfl⟩⟩)
    simp only [instruction,pc,Pure.pure,Except.pure]
    split
    · exact ⟨_,rfl,by simp⟩
    · rename_i impossible
      obtain ⟨v,vs,eq⟩ := List.exists_cons_of_ne_nil valid
      exact False.elim (impossible v vs eq)
  | discuss =>
    simp only [instruction,pc,Pure.pure,Except.pure]
    split <;> exact ⟨_,rfl,by simp⟩
  | _ =>
    simp only [instruction,pc,Pure.pure,Except.pure]
    exact ⟨_,rfl,by simp⟩

end Forward
