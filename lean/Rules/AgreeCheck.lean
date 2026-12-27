import Rules.AgreeKeep
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting

theorem all_true {lib s env name src t xs test}
    (input : eval lib s env src = .ok (.many .seq t xs))
    (run : eval lib s env (allOf name src test) = .ok (.b true)) :
    ∀ x ∈ xs, eval lib s ((name,x)::("累计." ++ name,.b true)::env) test = .ok (.b true) := by
  rw [allOf,eval.eq_8,input,E.b,eval.eq_1] at run
  have key : ("累计." ++ name == name) = false := by
    apply Bool.eq_false_iff.mpr
    intro eq
    have len := congrArg String.length (beq_iff_eq.mp eq)
    simp at len
    exact (by decide : "累计.".length ≠ 0) len
  have loop : ∀ a : V, xs.foldlM (fun r x => eval lib s ((name,x)::("累计." ++ name,r)::env)
      (both (acc name) test)) a = .ok (.b true) →
      a = .b true ∧ ∀ x ∈ xs, eval lib s ((name,x)::("累计." ++ name,.b true)::env) test = .ok (.b true) := by
    clear input run
    induction xs with
    | nil => intro a h; cases h; simp
    | cons x xs ih =>
      intro a h
      rw [List.foldlM_cons] at h
      obtain ⟨b,one,rest⟩ := ok_bind h
      obtain ⟨rfl,tail⟩ := ih b rest
      rw [both,eval.eq_6] at one
      obtain ⟨_,arg,body⟩ := ok_bind one
      simp only [acc,v,eval.eq_2,List.lookup_cons,key,beq_self_eq_true,need,Except.ok.injEq] at arg
      cases arg
      split at body <;> try contradiction
      split at body
      · rename_i ok
        subst_vars
        exact ⟨rfl,fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq.symm ▸ body) (tail y)⟩
      · rw [E.b,eval.eq_1] at body
        cases body
  exact (loop (.b true) run).2

theorem valid_check {lib s t xs}
    (run : eval lib s [("直接",.many .seq t xs)] (compatible (v "直接")) = .ok (.b true)) :
    Consistent xs := by
  intro a b c h k
  unfold compatible at run
  have test := all_true (t := t) (xs := xs) (by rw [v,eval.eq_2]; rfl) run _ h
  have final := all_true (t := t) (xs := xs) (by rw [v,eval.eq_2]; rfl) test _ k
  simpa [v,imp,E.eq,E.first,E.second,E.b,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,
    List.lookup_cons,need,Unary.apply,Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure] using final

def checkLink (lib : Library) := Linked lib "G2.相容" "直接" (compatible (v "直接"))

theorem consistent_if_checked {lib s env x t xs} (link : checkLink lib)
    (run : eval lib s env (.call "G2.相容" x) = .ok (.b true))
    (moved : eval lib s env x = .ok (.many .seq t xs)) : Consistent xs := by
  obtain ⟨_,eq⟩ := applied link moved
  rw [eq] at run
  exact valid_check run

theorem flat_subst {lib lib' s s' env env' name src src' t term}
    (srcEq : eval lib s env src = eval lib' s' env' src')
    (item : ∀ (x prev : V), eval lib s ((name,x)::("累计." ++ name,prev)::env) term =
      eval lib' s' ((name,x)::("累计." ++ name,prev)::env') term) :
    eval lib s env (flat name src t term) = eval lib' s' env' (flat name src' t term) := by
  have same : (fun (r x : V) => eval lib s ((name,x)::("累计." ++ name,r)::env) ((acc name).cat term)) =
      (fun (r x : V) => eval lib' s' ((name,x)::("累计." ++ name,r)::env') ((acc name).cat term)) := by
    funext r x
    simp only [E.cat,eval.eq_5,item,acc,v,eval.eq_2,List.lookup_cons,beq_self_eq_true]
  unfold flat
  rw [eval.eq_8,eval.eq_8,srcEq,same]
  simp only [E.empty,eval.eq_1]

end Rule.Agree
