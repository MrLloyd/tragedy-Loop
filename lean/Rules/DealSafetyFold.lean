import Rules.DealSafetyOffer
namespace Rule.Deal.Evidence
open Rule.Space Rule.Space.Safety Rule.Space.Cost Casting

/-- 经由原始 fold 求值追踪一个具体实物。 -/
def Has (x value : V) := ∃ k t xs, value = .many k t xs ∧ x ∈ xs

theorem append_has {x a b c} (run : Binary.apply .append a b = .ok c)
    (present : Has x a ∨ Has x b) : Has x c := by
  cases a <;> try contradiction
  cases b <;> try contradiction
  cases run
  rename_i k u xs l v ys
  have kept : x ∈ xs ++ ys := by
    rcases present with ⟨_,_,_,eq,mem⟩|⟨_,_,_,eq,mem⟩
    · cases eq; exact List.mem_append_left _ mem
    · cases eq; exact List.mem_append_right _ mem
  refine ⟨k,u,_,rfl,?_⟩
  cases k <;> simpa [arrange] using kept

theorem cat_left {lib s env l r c x} (run : eval lib s env (E.cat l r) = .ok c)
    (h : ∀ a, eval lib s env l = .ok a → Has x a) : Has x c := by
  rw [E.cat,eval.eq_5] at run
  obtain ⟨a,e,r⟩ := ok_bind run
  obtain ⟨_,_,pair⟩ := ok_bind r
  exact append_has pair (.inl (h _ e))

theorem cat_right {lib s env l r c x} (run : eval lib s env (E.cat l r) = .ok c)
    (h : ∀ a, eval lib s env r = .ok a → Has x a) : Has x c := by
  rw [E.cat,eval.eq_5] at run
  obtain ⟨_,_,r⟩ := ok_bind run
  obtain ⟨a,e,pair⟩ := ok_bind r
  exact append_has pair (.inr (h _ e))

theorem fold_has {xs : List V} {start result item target : V} {body : V → V → Result V}
    (ran : xs.foldlM body start = .ok result)
    (keep : ∀ prev y next, body prev y = .ok next → Has target prev → Has target next)
    (hit : ∀ prev next, body prev item = .ok next → Has target next)
    (seen : Has target start ∨ item ∈ xs) : Has target result := by
  induction xs generalizing start with
  | nil =>
    cases ran
    exact seen.resolve_right (by simp)
  | cons x xs ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨u,e,rest⟩ := ok_bind ran
    apply ih rest
    rcases seen with old|mem
    · exact .inl (keep _ _ _ e old)
    · rcases List.mem_cons.mp mem with rfl|tail
      · exact .inl (hit _ _ e)
      · exact .inr tail

theorem flat_has {lib s env source name body t ty xs result item target}
    (ran : eval lib s env (flat name source t body) = .ok result)
    (sourceEq : eval lib s env source = .ok (.many .seq ty xs))
    (hit : ∀ prev next, eval lib s ((name,item)::("累计." ++ name,prev)::env) body =
      .ok next → Has target next)
    (seen : item ∈ xs) : Has target result := by
  rw [flat,eval.eq_8,sourceEq,E.empty,eval.eq_1] at ran
  refine fold_has (body := fun z x => eval lib s ((name,x)::("累计." ++ name,z)::env)
      ((acc name).cat body)) (start := .many .seq t []) ran ?_ ?_ (.inr seen)
  · intro prev y next run has
    refine cat_left run ?_
    intro x e
    have ne : ("累计." ++ name == name) = false := by
      apply Bool.eq_false_iff.mpr
      intro eq
      have z := congrArg String.length (beq_iff_eq.mp eq)
      simp at z
      exact (by decide : "累计.".length ≠ 0) z
    simp only [acc,v,eval.eq_2,List.lookup_cons,ne,beq_self_eq_true,need] at e
    cases e
    exact has
  · intro prev next run
    exact cat_right run (hit prev)

theorem chosen {lib s env test a b result target} (run : eval lib s env (.cond test a b) = .ok result)
    (yes : eval lib s env a = .ok result → Has target result)
    (no : eval lib s env b = .ok result → Has target result) : Has target result := by
  rw [eval.eq_6] at run
  obtain ⟨_,_,r⟩ := ok_bind run
  split at r <;> try contradiction
  split at r
  · exact yes r
  · exact no r

end Rule.Deal.Evidence
