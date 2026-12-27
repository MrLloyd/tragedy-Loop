import Rules.DealSafetyReveal
namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Cost

def Clear (v : V) := ∀ k t xs, v = .many k t xs → ∀ x ∈ xs, Visible x

theorem clear_empty (k t) : Clear (.many k t []) := by
  intro a b xs eq
  cases eq
  simp

theorem clear_append {a b c} (run : Binary.apply .append a b = .ok c)
    (u : Clear a) (v : Clear b) : Clear c := by
  cases a <;> try contradiction
  cases b <;> try contradiction
  cases run
  rename_i k t xs l z ys
  intro kind ty row eq x mem
  cases eq
  have belongs : x ∈ xs ++ ys := by
    cases k <;> simpa [arrange] using mem
  exact (List.mem_append.mp belongs).elim (u _ _ _ rfl x) (v _ _ _ rfl x)

theorem cat_clean {lib s env l r c} (run : eval lib s env (E.cat l r) = .ok c)
    (left : ∀ a, eval lib s env l = .ok a → Clear a)
    (right : ∀ a, eval lib s env r = .ok a → Clear a) : Clear c := by
  rw [E.cat,eval.eq_5] at run
  obtain ⟨a,e,h⟩ := ok_bind run
  obtain ⟨b,g,pair⟩ := ok_bind h
  exact clear_append pair (left _ e) (right _ g)

theorem cond_clean {lib s env test a b result} (run : eval lib s env (.cond test a b) = .ok result)
    (yes : eval lib s env a = .ok result → Clear result)
    (no : eval lib s env b = .ok result → Clear result) : Clear result := by
  rw [eval.eq_6] at run
  obtain ⟨_,_,r⟩ := ok_bind run
  split at r <;> try contradiction
  split at r
  · exact yes r
  · exact no r

theorem one_clean {lib s env body result}
    (run : eval lib s env (E.one .seq body) = .ok result)
    (clean : ∀ x, eval lib s env body = .ok x → Visible x) : Clear result := by
  rw [E.one,eval.eq_4] at run
  obtain ⟨x,e,h⟩ := ok_bind run
  cases h
  intro _ _ _ eq
  cases eq
  simpa using clean x e

theorem empty_clean {lib s env t v} (run : eval lib s env (E.empty .seq t) = .ok v) :
    Clear v := by
  rw [E.empty,eval.eq_1] at run
  cases run
  exact clear_empty _ _ 

theorem fold_clean {xs : List V} {start result : V} {body : V → V → Result V}
    (run : xs.foldlM body start = .ok result) (initial : Clear start)
    (keep : ∀ prev item next, body prev item = .ok next → Clear prev → Clear next) :
    Clear result := by
  induction xs generalizing start with
  | nil => cases run; exact initial
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨u,step,rest⟩ := ok_bind run
    exact ih rest (keep _ _ _ step initial)

theorem flat_clean {lib s env source name body t result}
    (run : eval lib s env (flat name source t body) = .ok result)
    (clean : ∀ prev item next, eval lib s ((name,item)::("累计." ++ name,prev)::env) body =
      .ok next → Clear next) : Clear result := by
  rw [flat,eval.eq_8] at run
  obtain ⟨_,_,h⟩ := ok_bind run
  split at h <;> try contradiction
  rw [E.empty,eval.eq_1] at h
  obtain ⟨_,e,ran⟩ := ok_bind h
  cases e
  apply fold_clean ran (clear_empty _ _)
  intro prev item next step old
  refine cat_clean step ?_ (clean prev item)
  intro x hit
  have ne : ("累计." ++ name == name) = false := by
    apply Bool.eq_false_iff.mpr
    intro eq
    have z := congrArg String.length (beq_iff_eq.mp eq)
    simp at z
    exact (by decide : "累计.".length ≠ 0) z
  simp only [acc,v,eval.eq_2,List.lookup_cons,ne,beq_self_eq_true,need] at hit
  cases hit
  exact old

theorem hand_clean {lib s env x y} (run : eval lib s env (inHand x) = .ok y) : Visible y := by
  rw [inHand,E.pair,eval.eq_5] at run
  obtain ⟨_,_,h⟩ := ok_bind run
  simp [vacant,zone,E.key,E.pair,eval.eq_1,eval.eq_5,Bind.bind,Except.bind,Pure.pure,
    Except.pure,Binary.apply] at h
  subst y
  simp [Visible,location]

theorem base_clean {lib s env owner v} (run : eval lib s env (dealBase owner) = .ok v) :
    Clear v := by
  unfold dealBase at run
  apply flat_clean run
  intro _ _ _ branch
  apply cond_clean branch _ empty_clean
  intro good
  unfold collect at good
  apply flat_clean good
  intro _ _ _ step
  exact one_clean step (fun _ x => hand_clean x)

theorem stock_clean {lib s env value} (run : eval lib s env stock = .ok value) : Clear value := by
  unfold stock at run
  apply flat_clean run
  intro _ old next step
  apply cond_clean step _ empty_clean
  intro hit
  apply one_clean hit
  intro x e
  rw [eval.eq_6] at e
  obtain ⟨_,test,k⟩ := ok_bind e
  split at k <;> try contradiction
  split at k
  · rename_i yes
    simp [v,eval.eq_2,List.lookup_cons,need] at k
    subst x
    intro id target hidden
    subst old
    simp [v,zoneName,zone,E.first,E.second,E.eq,E.key,location,eval.eq_1,eval.eq_2,
      eval.eq_4,eval.eq_5,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,
      Binary.apply,Unary.apply] at test
    simp [test.symm] at yes
  · rw [E.pair,eval.eq_5] at k
    obtain ⟨_,_,k⟩ := ok_bind k
    simp [vacant,zone,E.key,E.pair,eval.eq_1,eval.eq_5,Bind.bind,Except.bind,Pure.pure,
      Except.pure,Binary.apply] at k
    subst x
    simp [Visible,location]

theorem dealt_clean {lib s env result} (run : eval lib s env dealt = .ok result) : Clear result := by
  rw [dealt,eval.eq_7] at run
  obtain ⟨_,_,k⟩ := ok_bind run
  rw [eval.eq_8,deals,klist,eval.eq_1] at k
  obtain ⟨_,e,h⟩ := ok_bind k
  cases e
  obtain ⟨_,init,ran⟩ := ok_bind h
  apply fold_clean ran (stock_clean init)
  intro prev player next branch old
  apply cond_clean branch
  · intro yes
    apply cat_clean yes
    · intro grant hg
      unfold dealGrant at hg
      exact one_clean hg (fun _ x => hand_clean x)
    · intro row hr
      refine cat_clean hr ?_ (fun _ e => base_clean e)
      intro x got
      simp [v,eval.eq_2,List.lookup_cons,need] at got
      exact got ▸ old
  · intro no
    refine cat_clean no ?_ (fun _ e => base_clean e)
    intro x got
    simp [v,eval.eq_2,List.lookup_cons,need] at got
    exact got ▸ old

end Rule.Deal.Evidence
