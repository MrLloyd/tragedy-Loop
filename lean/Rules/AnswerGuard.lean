import Rules.AnswerDomain
namespace Rule.Finale.Answers
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting Round Rule.Progress

theorem empty_result {lib s env x b} (run : eval lib s env (empty x) = .ok (.b b)) :
    ∃ k t xs, eval lib s env x = .ok (.many k t xs) ∧ (xs = [] ↔ b = true) := by
  rw [empty,E.eq,eval.eq_5] at run
  obtain ⟨_,size,e⟩ := ok_bind run
  rw [E.size,eval.eq_4] at size
  obtain ⟨v,val,len⟩ := ok_bind size
  rw [E.n,eval.eq_1] at e
  obtain ⟨_,zero,h⟩ := ok_bind e
  cases zero
  cases v <;> try contradiction
  case many k t xs =>
    cases len
    cases h
    exact ⟨_,_,_,val,by simp⟩

theorem empty_run {lib s env x} (run : eval lib s env (empty x) = .ok (.b true)) :
    ∃ k t, eval lib s env x = .ok (.many k t []) := by
  obtain ⟨_,_,_,h,eq⟩ := empty_result run
  rw [eq.mpr rfl] at h
  exact ⟨_,_,h⟩

theorem active_seats {s pt} (full : Complete program.schema (snapshot s)) (eligible : Eligible s)
    (time : pt ∈ [90,91,92]) {lib env k t} :
    eval lib (scene s pt) env locked ≠ .ok (.many k t []) := by
  have g : grant program.schema 91 .now "eligible" = some ownersT := by decide +kernel
  obtain ⟨d,h,ty⟩ := permission g
  obtain ⟨v,held,ok⟩ := full.1 _ _ h
  change Ty.many .seq Deal.seatT = d.ty at ty
  rw [← ty] at ok
  obtain ⟨_,rfl,_⟩ := typed_many ok
  change s.now.lookup _ = _ at held
  intro e
  rw [locked,field_now ((look s time (by simp : "eligible" ∈ _)).trans held)] at e
  cases e
  exact eligible _ held

theorem starts_live {s env} (full : Complete program.schema (snapshot s)) (eligible : Eligible s)
    (run : eval program.library (scene s 90) env (empty Flow.skip) = .ok (.b true)) :
    ∃ t qs, keyList (scene s 90) = .ok (.many .seq t qs) ∧ qs ≠ [] := by
  obtain ⟨_,_,result⟩ := empty_run run
  rw [skip_call,noQs,eval.eq_6] at result
  obtain ⟨_,guard,test⟩ := ok_bind result
  split at test <;> try contradiction
  split at test
  · exact False.elim (active_seats full eligible (by decide : 90 ∈ [90,91,92]) test)
  · rename_i ne
    obtain ⟨_,_,_,todoEq,nonempty⟩ := empty_result guard
    rw [initial_todo] at todoEq
    obtain ⟨t,q,keys,eq⟩ := open_inv (held full (by decide : 90 ∈ [90,91,92])) todoEq
    exact ⟨t,q,keys,fun nil => ne (nonempty.mp ((V.many.inj eq).2.2.trans (by simp [remaining,nil])))⟩

end Rule.Finale.Answers
