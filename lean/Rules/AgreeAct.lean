import Rules.AgreeMotion
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting
open Round

theorem follow_right {ds u v} (h : follows (.right::ds) u)
    (k : Unary.apply .snd u = .ok v) : follows ds v := by
  cases u <;> try contradiction
  cases k
  exact h _ _ rfl

theorem follow_left {ds u v} (h : follows (.left::ds) u)
    (k : Unary.apply .fst u = .ok v) : follows ds v := by
  cases u <;> try contradiction
  cases k
  exact h _ _ rfl

theorem from_lookup {lib s env u ds src key needle fallback}
    (src_ok : ∀ rows, eval lib s env src = .ok rows → follows (.each::.right::ds) rows)
    (empty_ok : narrow fallback ds = true)
    (diff : ("命中." ++ key == key) = false)
    (run : eval lib s env (Deal.lookup key src needle fallback) = .ok u) : follows ds u := by
  rw [Deal.lookup,eval.eq_8] at run
  obtain ⟨_,rows,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  obtain ⟨_,ini,rest⟩ := ok_bind rest
  refine accumulates (follows ds) (narrow_sound empty_ok ini) rest ?_
  intro a x b hx ha e
  rw [eval.eq_6] at e
  obtain ⟨_,_,k⟩ := ok_bind e
  split at k <;> try contradiction
  split at k
  · rw [E.second,eval.eq_4] at k
    obtain ⟨_,hit,snd⟩ := ok_bind k
    simp only [v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Except.ok.injEq] at hit
    cases hit
    exact follow_right (src_ok _ rows x ⟨_,_,_,rfl,hx⟩) snd
  · simp only [v,eval.eq_2,List.lookup_cons,diff,beq_self_eq_true,need,Except.ok.injEq] at k
    cases k
    exact ha

def actMoves := (E.call "G12.声明" Flow.x).second.second.second.first
set_option maxRecDepth 5000 in
theorem act_consistent {s env t xs}
    (run : eval program.library s env actMoves = .ok (.many .seq t xs)) : Consistent xs := by
  rw [actMoves,E.first,eval.eq_4] at run
  obtain ⟨_,k,l⟩ := ok_bind run
  rw [E.second,eval.eq_4] at k
  obtain ⟨_,k,r₁⟩ := ok_bind k
  rw [E.second,eval.eq_4] at k
  obtain ⟨_,k,r₂⟩ := ok_bind k
  rw [E.second,eval.eq_4] at k
  obtain ⟨out,k,r₃⟩ := ok_bind k
  have pos : locate "G12.声明" program.library = some
      (⟨"G12.声明","输入",optionT,.pair stampT payloadT,actTaken⟩,program.library.drop 2) := by rfl
  rw [eval.eq_9,pos] at k
  obtain ⟨input,_,decl⟩ := ok_bind k
  change eval (program.library.drop 2) s [("输入",input)] actTaken = .ok out at decl
  have h : follows selection out := by
    unfold actTaken at decl
    refine from_lookup ?_ (by decide +kernel) (by decide) decl
    intro rows e
    have pos2 : locate "G12.J任意" (program.library.drop 2) =
        some (pureDef "G12.J任意" (seqT powerT) powersTable,program.library.drop 3) := by rfl
    rw [actTable,expr,eval.eq_9,pos2] at e
    obtain ⟨a,_,e⟩ := ok_bind e
    exact narrow_sound powers (lib := program.library.drop 3) (s := s) (env := [("_单位",a)]) e
  exact follow_left (follow_right (follow_right (follow_right h r₃) r₂) r₁) l _ _ rfl

end Rule.Agree
