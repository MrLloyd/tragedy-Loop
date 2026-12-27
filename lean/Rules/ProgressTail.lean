import Rules.ProgressForce
namespace Rule.Progress
open Casting Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Event.Evidence

theorem exit_evaluation {p s n layout env g out} (checked : Checked p n layout)
    (full : Complete p.schema (snapshot s)) (fit : Fits env layout)
    (mem : (g,out) ∈ n.effect.exits) :
    Returns (eval p.library (restrict p.schema n.point (snapshot s)) env g) .bit :=
  checked_eval checked full fit (checked.exits.2 g out mem).1

theorem guard_three {p s n x nx y ny a b c} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (mem : n ∈ p.nodes)
    (op : Opposite x nx) (op' : Opposite y ny)
    (routes : n.effect.exits =
      [(x,.push a),(both nx y,.push b),(both nx ny,.push c)]) : Connections p s n := by
  obtain ⟨_,checked⟩ := verify_checked verified mem
  apply connect checked full
  intro env fit
  have tested := decided_three op op'
    (exit_evaluation checked full fit (out := .push a) (by rw [routes]; simp))
    (exit_evaluation checked full fit (out := .push b) (by rw [routes]; simp))
  unfold ExitReady exits
  rw [routes]
  rcases tested with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩ <;>
    simp only [List.filter_cons,List.filter_nil,u,v,w,Bool.false_eq_true,if_false,if_true] <;>
    exact ⟨_,_,rfl,trivial⟩

theorem two_remaining {lib s env x nx y ny z} (op : Opposite x nx) (op' : Opposite y ny)
    (first : Returns (eval lib s env x) .bit)
    (second : Returns (eval lib s env (both nx y)) .bit)
    (third : Returns (eval lib s env (every [nx,ny,z])) .bit) :
    let test := fun e => yes (eval lib s env e)
    let a := test x
    let b := test (both nx y)
    let c := test (every [nx,ny,z])
    let d := test (every [nx,ny,no z])
    (a = true ∧ b = false ∧ c = false ∧ d = false) ∨
    (a = false ∧ b = true ∧ c = false ∧ d = false) ∨
    (a = false ∧ b = false ∧ c = true ∧ d = false) ∨
    (a = false ∧ b = false ∧ c = false ∧ d = true) := by
  obtain ⟨i,hi⟩ := bit_value first
  have hi' := flip_exact op hi
  simp only [every,List.foldr_cons,List.foldr_nil,both,Death.eval_cond hi',hi] at second third ⊢
  cases i
  · change Returns (eval lib s env y) .bit at second
    obtain ⟨j,hj⟩ := bit_value second
    have hj' := flip_exact op' hj
    simp only [Bool.not_false,if_true,hj,Death.eval_cond hj'] at third ⊢
    cases j
    · change Returns (eval lib s env (.cond z (.b true) (.b false))) .bit at third
      obtain ⟨_,h,_⟩ := third
      obtain ⟨v,hv⟩ := cond_bit h
      have hv' := flip_exact (b := no z) (.inr rfl) hv
      simp only [Bool.not_false,if_true,Death.eval_cond hv,Death.eval_cond hv']
      cases v <;> simp [E.b,yes,eval.eq_1,Pure.pure,Except.pure]
    · simp [E.b,yes,eval.eq_1,Pure.pure,Except.pure]
  · simp [E.b,yes,eval.eq_1,Pure.pure,Except.pure]

theorem guard_four {p s n x nx y ny z a b c d} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (mem : n ∈ p.nodes)
    (op : Opposite x nx) (op' : Opposite y ny)
    (routes : n.effect.exits =
      [(x,.push a),(both nx y,.push b),(every [nx,ny,z],.push c),(every [nx,ny,no z],.push d)]) :
    Connections p s n := by
  obtain ⟨_,checked⟩ := verify_checked verified mem
  apply connect checked full
  intro env fit
  have tested := two_remaining (z := z) op op'
    (exit_evaluation checked full fit (out := .push a) (by rw [routes]; simp))
    (exit_evaluation checked full fit (out := .push b) (by rw [routes]; simp))
    (exit_evaluation checked full fit (out := .push c) (by rw [routes]; simp))
  unfold ExitReady exits
  rw [routes]
  rcases tested with ⟨t,u,v,w⟩|⟨t,u,v,w⟩|⟨t,u,v,w⟩|⟨t,u,v,w⟩ <;>
    simp only [List.filter_cons,List.filter_nil,t,u,v,w,Bool.false_eq_true,if_false,if_true] <;>
    exact ⟨_,_,rfl,trivial⟩

theorem daily_tail {p s n winner demand a b} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (mem : n ∈ p.nodes)
    (routes : n.effect.exits =
      [(no (empty winner),.endGame winner),(both (empty winner) demand,.push a),
       (both (both (empty winner) (no demand)) (.b true),.push b)]) : Connections p s n := by
  obtain ⟨_,checked⟩ := verify_checked verified mem
  apply connect checked full
  intro env fit
  have tested := decided_three (x := no (empty winner)) (nx := empty winner)
    (y := demand) (ny := no demand) (.inl rfl) (.inr rfl)
    (exit_evaluation checked full fit (out := .endGame winner) (by rw [routes]; simp))
    (exit_evaluation checked full fit (out := .push a) (by rw [routes]; simp))
  have simplify : ∀ e, yes (eval p.library (restrict p.schema n.point (snapshot s)) env (both e (.b true))) =
      yes (eval p.library (restrict p.schema n.point (snapshot s)) env e) := by
    intro e
    simp only [both,eval.eq_6,E.b,eval.eq_1]
    cases eval p.library (restrict p.schema n.point (snapshot s)) env e with
    | error => rfl
    | ok v => cases v <;> try rfl
              case b flag => cases flag <;> rfl
  unfold ExitReady exits
  rw [routes]
  simp only [List.filter_cons,List.filter_nil,simplify]
  rcases tested with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩ <;>
    simp only [u,v,w,Bool.false_eq_true,if_false,if_true]
  · refine ⟨_,_,rfl,?_⟩
    intro e
    simp [no,empty,E.size,E.eq,E.n,eval.eq_1,eval.eq_4,eval.eq_5,e,yes,Unary.apply,Binary.apply,
      Bind.bind,Except.bind,Pure.pure,Except.pure] at u
  · exact ⟨_,_,rfl,trivial⟩
  · exact ⟨_,_,rfl,trivial⟩

end Rule.Progress
