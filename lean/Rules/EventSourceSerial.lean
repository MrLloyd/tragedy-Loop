import Rules.EventSourceWrite

namespace Rule.Source
open Casting Space.Cost Space.Safety Machine Event.Evidence Death Invariant
set_option maxRecDepth 6000
set_option maxHeartbeats 500000

theorem both_right {lib s env a b} (trueAt : eval lib s env (both a b) = .ok (.b true)) :
    eval lib s env b = .ok (.b true) := by
  rw [both,eval.eq_6] at trueAt
  obtain ⟨v,test,h⟩ := ok_bind trueAt
  cases v <;> try contradiction
  rename_i flag
  cases flag
  · change eval lib s env (.b false) = _ at h
    rw [E.b,eval.eq_1] at h
    cases h
  · exact h

theorem absent_of_no {lib s env a} (test : eval lib s env (no a) = .ok (.b true)) :
    eval lib s env a = .ok (.b false) := by
  rw [no,eval.eq_4] at test
  obtain ⟨v,h,r⟩ := ok_bind test
  cases v <;> try contradiction
  rename_i flag
  cases flag
  · exact h
  · cases r

theorem either_yes {lib s env a b x y r}
    (aOrB : eval lib s env a = .ok (.b true) ∨ eval lib s env b = .ok (.b true))
    (run : eval lib s env (.cond (either a b) x y) = .ok r) : eval lib s env x = .ok r := by
  rw [eval.eq_6] at run
  obtain ⟨v,test,branch⟩ := ok_bind run
  have pos : v = .b true := by
    rw [either,eval.eq_6] at test
    obtain ⟨u,first,rest⟩ := ok_bind test
    cases u <;> try contradiction
    rename_i flag
    cases flag
    · have right := aOrB.resolve_left (by rw [first];simp)
      exact Except.ok.inj (rest.symm.trans right)
    · change eval lib s env (.b true) = _ at rest
      rw [E.b,eval.eq_1] at rest
      cases rest; rfl
  subst v
  exact branch

theorem actual_serial {n g s env lib}
    (pos : single n g = true)
    (guard : eval lib s env g = .ok (.b true)) :
    ∃ x, has n "serial" x = true ∧ ∀ mid r, (n.effect.pre.isEmpty = true → mid = s) →
      eval lib mid env x = .ok r → eval lib mid env Stock.nowId = .ok r := by
  simp only [single,Bool.or_eq_true,Bool.and_eq_true] at pos
  rcases pos with ((((plain|⟨test,w⟩)|⟨test,w⟩)|⟨⟨test,empty⟩,w⟩)|⟨test,w⟩)|⟨test,w⟩
  · exact ⟨_,plain,fun _ _ _ e => e⟩
  · rw [sameE_eq test] at guard
    refine ⟨_,w,?_⟩
    intro mid r _ run
    have neg := absent_of_no guard
    have h : eval lib mid env Round.hostEnd = .ok (.b false) := by
      simp only [Round.hostEnd,Flow.x,E.first,E.eq,v,txt,E.key,eval.eq_1,eval.eq_2,eval.eq_4,
        eval.eq_5] at neg ⊢
      exact neg
    rw [eval_cond h] at run
    exact run
  · rw [sameE_eq test] at guard
    refine ⟨_,w,?_⟩
    intro mid r _ run
    rw [eval_cond ((Agree.act_fixed lib s mid env).symm.trans guard)] at run
    exact run
  · refine ⟨_,w,?_⟩
    intro mid r same run
    rw [same empty] at run ⊢
    apply either_yes _ run
    rcases test with h|h <;> rw [sameE_eq h] at guard
    · exact .inl guard
    · exact .inr (both_right guard)
  · rw [sameE_eq test] at guard
    refine ⟨_,w,?_⟩
    intro mid r _ run
    have tree := both_right guard
    have h : eval lib mid env Friendly.isTree = .ok (.b true) :=
      (Agree.act_fixed lib s mid env).symm.trans tree
    rw [eval_cond h] at run
    exact run
  · rw [sameE_eq test] at guard
    refine ⟨_,w,?_⟩
    intro mid r _ run
    have h : eval lib mid env Friendly.wantsRise = .ok (.b true) := by
      simp only [Friendly.wantsRise,Flow.x,E.first,E.eq,v,txt,E.key,eval.eq_1,eval.eq_2,eval.eq_4,
        eval.eq_5] at guard ⊢
      exact guard
    rw [eval_cond h] at run
    exact run

theorem prepared_single {s u n l env g}
    (full : Complete Round.program.schema (snapshot s)) (m : n.node ∈ Round.program.nodes)
    (run : execute Round.program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    (pos : single n.node g = true)
    (guard : eval Round.program.library (restrict Round.program.schema n.node.point (snapshot s))
        (env ++ n.env) g = .ok (.b true))
    (fixed : frame n.node "used" = true) : SingleReady u := by
  rw [actual_view m] at guard
  obtain ⟨x,write,ready⟩ := actual_serial pos guard
  obtain ⟨mid,ids,v,read,computed,look⟩ := committed full m run bound write
  have eq := ready _ _ (fun nil => congrArg view (read.empty nil)) computed
  rw [fresh_exact read.frozen] at eq
  cases eq
  refine ⟨_,look,?_⟩
  rw [old_book run fixed,read.book]
  intro mem
  obtain ⟨i,hi,same⟩ := List.mem_map.mp mem
  exact Nat.ne_of_lt (above ids s.log.length i hi) (V.n.inj same)

end Rule.Source
