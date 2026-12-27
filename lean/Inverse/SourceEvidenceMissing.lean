import Inverse.RecoverCover

/-! F2.缺来源 的正式检查蕴含每张省写来源的普通卡至多有一个备选袋。
    见 docs/inverse/script-key.md。 -/
namespace Inverse.SourceEvidence
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence
open CastingPlan RecoverPlan

set_option maxRecDepth 11000
set_option maxHeartbeats 1500000

variable {r : Row} {raw cards : List V} {ns : List String} {p : Plan} {m : String}

abbrev needLib := after checks "F2.缺来源"
abbrev needEnv (raw : List V) := allocEnv raw
abbrev needCard (raw : List V) (x prior : V) := ("待定卡",x)::("缺项",prior)::needEnv raw
abbrev pending := v "待定卡"
abbrev tooMany := lt (.n 1) (sourceTypes pending).size
abbrev ambiguous := every [Casting.ordinary pending,empty (castSources pending),tooMany]
abbrev report := problem (txt "缺输入") (txt "槽来源") (.un .just pending.first)
abbrev judge := E.cond (present (v "缺项")) (v "缺项") (.cond ambiguous report pass)

theorem missing_pass (valid : Valid r) :
    ∃ t, eval needLib (validView r) locals missingSource = .ok (.null t) := by
  have params := params_pass valid
  unfold paramsOK at params
  have amt := checked_each params _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
  have same : eval needLib (validView r) locals amountOK =
      eval paramLib (validView r) locals amountOK := by
    simp only [amountOK,hasValue,imp,le,Casting.get,present,ex,eval.eq_6,eval.eq_4,
      eval.eq_5,E.n,eval.eq_1,f,eval.eq_3]
  have on := same.trans amt
  have link : Linked checks "F2.缺来源" "_单位" (.cond amountOK missingSource pass) :=
    ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨args,t,ok⟩ := passed valid ("F2.缺来源",.cond amountOK missingSource pass)
    (List.mem_iff_getElem?.mpr ⟨4,rfl⟩)
  change eval checks _ _ (expr "F2.缺来源") = _ at ok
  rw [unit_call link,Death.eval_cond on,if_pos rfl] at ok
  exact ⟨t,ok⟩

theorem judge_pass {x prior : V} {u : Ty}
    (ok : eval needLib (validView r) (needCard raw x prior) judge = .ok (.null u)) :
    ∃ w, prior = .null w ∧
      eval needLib (validView r) (needCard raw x prior) ambiguous = .ok (.b false) := by
  obtain ⟨flag,h⟩ := cond_bit ok
  rw [judge,Death.eval_cond h] at ok
  cases flag
  · rw [if_neg (by decide)] at ok
    obtain ⟨b,hb⟩ := cond_bit ok
    rw [Death.eval_cond hb] at ok
    cases b
    · simp only [present,v,eval.eq_2,eval.eq_4,needCard,List.lookup_cons,need,
        Bind.bind,Except.bind] at h
      cases prior <;> try contradiction
      exact ⟨_,rfl,hb⟩
    · rw [if_pos rfl,report,problem,eval.eq_4] at ok
      obtain ⟨_,_,abs⟩ := ok_bind ok
      cases abs
  · rw [if_pos rfl] at ok
    simp [v,eval.eq_2,needCard,List.lookup_cons,need] at ok
    subst prior
    simp [present,v,eval.eq_4,eval.eq_2,needCard,List.lookup_cons,need,Unary.apply,
      Bind.bind,Except.bind] at h

end Inverse.SourceEvidence
