import Rules.AgreeFactor
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting Round

theorem joined {P lib s env x y} (l : GoodFactors P lib s env x) (r : GoodFactors P lib s env y) :
    GoodFactors P lib s env (x.cat y) := by
  intro out z e m
  rcases from_cat e m with ⟨_,run,seen⟩|⟨_,run,seen⟩
  · exact l run seen
  · exact r run seen

theorem inserted {P lib s env xs gs}
    (single : ∀ a prev, GoodFactors P lib s (("五源",a)::("先前组",prev)::env) gs) :
    GoodFactors P lib s env (E.fold "五源" "先前组" xs (.empty .seq (Joint.row jointT))
      (gs.cat (v "先前组"))) := by
  intro out z e m
  rw [eval.eq_8] at e
  obtain ⟨_,_,h⟩ := ok_bind e
  split at h <;> try contradiction
  rw [E.empty,eval.eq_1] at h
  refine accumulates (fun u => Has z u → OneGood (suitable P) z) ?_ h ?_ m
  · rintro ⟨_,_,_,eq,h⟩; cases eq; contradiction
  intro prev a y _ ih step here
  rcases from_cat step here with ⟨_,run,seen⟩|⟨_,run,seen⟩
  · exact single a prev run seen
  · simp [v,eval.eq_2,List.lookup_cons,need] at run
    cases run
    exact ih seen

theorem stationary {P lib s env flag name src t body}
    (h : onlyStill (flat name src t body)) :
    GoodFactors P lib s env (factor flag (flat name src t body)) := by
  apply factor_good flat_seq
  intro u y ys e
  exact ⟨[],h e ⟨_,_,_,rfl,List.mem_cons_self ..⟩,by simp⟩

set_option maxRecDepth 8000 in
theorem fifth_good {lib s env} :
    GoodFactors (firstDest lib s env) lib s env fifthFactors := by
  unfold fifthFactors
  apply joined
  · apply inserted
    intro a prev
    apply stationary
    exact still_collect
  · apply inserted
    intro a prev
    apply joined
    · apply stationary
      exact still_flat still_collect
    apply joined
    · exact factor_good flat_seq (fun hit => flee_one (a := a) (prev := prev) hit)
    · apply stationary
      exact still_collect

theorem combination_good {lib s env out}
    (run : eval lib s env combinations = .ok out) :
    OneGood (AllGood (suitable (firstDest lib s env))) out :=
  product_has _ (fun _ e _ m => fifth_good e m) run

theorem agrees_first {lib s env xs lib' s'}
    (h : ∀ z ∈ xs, firstDest lib s env z) :
    eval lib' s' [("直接",.many .seq locT xs)] (compatible (v "直接")) = .ok (.b true) := by
  unfold compatible
  have outer : eval lib' s' [("直接",.many .seq locT xs)] (v "直接") = .ok (.many .seq locT xs) := by
    rw [v,eval.eq_2]; rfl
  have loop : xs.all (fun _ => true) = true := by simp
  have all : ∀ x ∈ xs, eval lib' s' [("指令一",x),("累计." ++ "指令一",.b true),("直接",.many .seq locT xs)]
      (allOf "指令二" (v "直接") (imp ((v "指令一").first.eq (v "指令二").first)
        ((v "指令一").second.eq (v "指令二").second))) = .ok (.b true) := by
    intro x hx
    obtain ⟨a,b,_,_,_,rfl,_⟩ := h _ hx
    refine (all_rows (t := locT) (xs := xs) (ok := fun _ => true) (by rw [v,eval.eq_2]; rfl) ?_).trans
      (by rw [loop])
    intro y hy
    obtain ⟨u,w,_,_,_,rfl,_⟩ := h _ hy
    by_cases same : a = u
    · subst u
      have eq := functional (h _ hx) (h _ hy)
      subst w
      simp [imp,v,E.eq,E.first,E.second,E.b,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,
        List.lookup_cons,need,Unary.apply,Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure]
    · simp [imp,v,E.eq,E.first,E.second,E.b,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,
        List.lookup_cons,need,Unary.apply,Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure,same]
  exact (all_rows (ok := fun _ => true) outer all).trans (by rw [loop])

end Rule.Agree
