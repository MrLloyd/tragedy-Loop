import Space.SafetyRules

namespace Rule.Space.Safety
open Control Machine Cost

theorem positive_lit {lib s t x xs} :
    Positive lib s (.lit (.many .seq t (x::xs))) := by
  intro t h
  rw [eval.eq_1] at h
  cases h

theorem positive_one {lib s x} : Positive lib s (.one .seq x) := by
  intro t h
  rw [E.one,eval.eq_4] at h
  obtain ⟨_,_,h⟩ := ok_bind h
  cases h

theorem positive_cat {lib s x y} (pos : Positive lib s x) :
    Positive lib s (E.cat x y) := by
  intro t h
  rw [E.cat,eval.eq_5] at h
  obtain ⟨a,p,step⟩ := ok_bind h
  obtain ⟨b,eq,app⟩ := ok_bind step
  clear step h
  cases a <;> try contradiction
  case many k a xs =>
    cases b <;> try contradiction
    cases k with
    | seq =>
      cases xs
      · exact pos _ p
      · cases app
    | bag | set => cases app

theorem positive_if {lib s t x y} (a : Positive lib s x) (b : Positive lib s y) :
    Positive lib s (.cond t x y) := by
  intro u h
  rw [eval.eq_6] at h
  obtain ⟨_,_,h⟩ := ok_bind h
  split at h <;> try contradiction
  split at h
  · exact a _ h
  · exact b _ h

theorem yes_not {lib s env g} (typed : Returns (eval lib s env g) .bit) :
    yes (eval lib s env (.un .not g)) = !yes (eval lib s env g) := by
  obtain ⟨v,h,t⟩ := typed
  obtain ⟨b,rfl⟩ := typed_bit t
  rw [eval.eq_4,h]
  cases b <;> rfl

theorem nonempty_guard {lib s x}
    (on : yes (eval lib s [] (.un .not (x.size.eq (.n 0)))) = true) : Positive lib s x := by
  intro t e
  simp [E.size,E.eq,E.n,eval.eq_1,eval.eq_4,eval.eq_5,e,yes,Unary.apply,Binary.apply,
    Bind.bind,Except.bind,Pure.pure,Except.pure] at on

theorem decided_single {p s k n}
    (only : p.nodes.filter (·.key == k) = [n])
    (on : n.guard = .b true) : Decided p s k := by
  refine ⟨n,?_⟩
  simp [guards,only,on,E.b,yes,eval.eq_1,Pure.pure,Except.pure]

theorem decided_pair {p s k a b} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s))
    (rows : p.nodes.filter (·.key == k) = [a,b])
    (point : a.point = b.point)
    (pair : b.guard = .un .not a.guard ∨ a.guard = .un .not b.guard) : Decided p s k := by
  have typed : ∀ n ∈ [a,b], Returns
      (eval p.library (restrict p.schema n.point (snapshot s)) [] n.guard) .bit := by
    intro n m
    rw [← rows] at m
    obtain ⟨_,check⟩ := verify_checked verified (List.mem_filter.mp m).1
    exact checked_eval check full (vacuous _) check.guard
  unfold Decided guards
  simp only [rows,List.filter_cons,List.filter_nil]
  rcases pair with op|op
  · rw [← point,op,yes_not (typed a (by simp))]
    cases yes (eval p.library (restrict p.schema a.point (snapshot s)) [] a.guard) <;> simp
  · rw [point,op,yes_not (typed b (by simp))]
    cases yes (eval p.library (restrict p.schema b.point (snapshot s)) [] b.guard) <;> simp

theorem connect_fork {p s n g a b} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (mem : n ∈ p.nodes)
    (pair : n.effect.exits = [(g,.push a),(.un .not g,.push b)]) : Connections p s n := by
  obtain ⟨_,checked⟩ := verify_checked verified mem
  apply connect checked full
  intro env fit
  have first := checked_eval checked full fit
    (checked.exits.2 g (.push a) (by rw [pair]; simp)).1
  unfold ExitReady exits
  simp only [pair,List.filter_cons,List.filter_nil,yes_not first]
  cases yes (eval p.library (restrict p.schema n.point (snapshot s)) env g) <;>
    exact ⟨_,_,rfl,trivial⟩

theorem connect_winner {p s n a w} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (mem : n ∈ p.nodes)
    (pair : n.effect.exits = [(w.size.eq (.n 0),.push a),
      (.un .not (w.size.eq (.n 0)),.endGame w)]) : Connections p s n := by
  obtain ⟨_,checked⟩ := verify_checked verified mem
  apply connect checked full
  intro env fit
  have first := checked_eval checked full fit
    (checked.exits.2 _ (.push a) (by rw [pair]; exact List.mem_cons_self ..)).1
  unfold ExitReady exits
  simp only [pair,List.filter_cons,List.filter_nil,yes_not first]
  cases h : yes (eval p.library (restrict p.schema n.point (snapshot s)) env (w.size.eq (.n 0)))
  · simp only [Bool.false_eq_true,if_false,Bool.not_false,if_true]
    refine ⟨_,_,rfl,?_⟩
    intro empty
    simp [E.size,E.eq,E.n,eval.eq_1,eval.eq_4,eval.eq_5,empty,yes,Unary.apply,Binary.apply,
      Bind.bind,Except.bind,Pure.pure,Except.pure] at h
  · exact ⟨_,_,rfl,trivial⟩

end Rule.Space.Safety
