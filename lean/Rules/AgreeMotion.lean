import Rules.AgreeShape
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting

/-- 根据实际折叠追到唯一的卡实参。每张卡的计算只依赖自己、明牌及同一冻结盘。 -/
def motionTerm : E :=
  match Deal.motion with
  | .bind _ _ (.fold _ _ _ _ (.bin .append _ term)) => term
  | _ => .b false

theorem motion_row {lib s env x dest prev a out}
    (e : eval lib s (("移卡",a)::("累计.移卡",prev)::env) motionTerm = .ok out)
    (seen : Has (.pair x dest) out) :
    eval lib s (("移卡",x)::env) motionTerm = .ok (.many .seq (V.pair x dest).ty [.pair x dest]) := by
  have same : eval lib s (("移卡",a)::env) motionTerm = .ok out :=
    (SameBatch.omission lib s "累计.移卡" prev env motionTerm (by decide +kernel) [("移卡",a)]).symm.trans e
  have test := same
  simp only [motionTerm,motion,flat,E.cat] at test
  rw [eval.eq_7] at test
  obtain ⟨_,_,test⟩ := ok_bind test
  rw [eval.eq_7] at test
  obtain ⟨_,_,test⟩ := ok_bind test
  rw [eval.eq_6] at test
  obtain ⟨_,_,test⟩ := ok_bind test
  split at test <;> try contradiction
  split at test
  · rw [E.one,eval.eq_4] at test
    obtain ⟨_,input,done⟩ := ok_bind test
    rw [E.pair,eval.eq_5] at input
    obtain ⟨u,lookup,input⟩ := ok_bind input
    obtain ⟨v,_,eq⟩ := ok_bind input
    have h : a = u := by simpa [Casting.v,eval.eq_2,List.lookup_cons,need] using lookup
    cases eq
    cases done
    obtain ⟨_,_,_,q,p⟩ := seen
    cases q
    rw [List.mem_singleton] at p
    cases p
    subst a
    exact same
  · rw [E.empty,eval.eq_1] at test
    cases test
    obtain ⟨_,_,_,q,p⟩ := seen
    cases q
    contradiction

theorem motion_consistent {lib s env t xs}
    (e : eval lib s env motion = .ok (.many .seq t xs)) : Consistent xs := by
  change eval lib s env (.bind "所有明牌" shown (flat "移卡" live locT motionTerm)) = _ at e
  rw [eval.eq_7] at e
  obtain ⟨_,_,rest⟩ := ok_bind e
  intro a b c l r
  obtain ⟨_,_,_,one,h⟩ := from_flat (by decide : "移卡" ≠ "累计.移卡") rfl rest
    (show Has (.pair a b) _ from ⟨_,_,_,rfl,l⟩)
  obtain ⟨_,_,_,two,k⟩ := from_flat (by decide : "移卡" ≠ "累计.移卡") rfl rest
    (show Has (.pair a c) _ from ⟨_,_,_,rfl,r⟩)
  have eq := (motion_row one h).symm.trans (motion_row two k)
  exact (V.pair.inj (List.cons.inj (V.many.inj (Except.ok.inj eq)).2.2).1).2

end Rule.Agree
