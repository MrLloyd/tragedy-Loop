import Rules.ProgressMove
import Space.SafetyDirect
namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Cost Rule.Space.Safety

private theorem cannot_append {a t u x} :
    Binary.apply .append a (.many .seq u [x]) ≠ .ok (.many .seq t []) := by
  intro h
  cases a <;> try contradiction
  case many k v xs =>
    cases k with
    | seq => cases xs <;> cases h
    | set | bag => cases h

private theorem collect_empty {lib s env name body t start} {xs : List V}
    (run : xs.foldlM (fun z x => eval lib s ((name,x)::("累计." ++ name,z)::env)
      ((acc name).cat (E.one .seq body))) start = .ok (.many .seq t [])) :
    xs = [] ∧ start = .many .seq t [] := by
  induction xs generalizing start with
  | nil => cases run; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,rest⟩ := ok_bind run
    rw [(ih rest).2,E.cat,eval.eq_5] at step
    obtain ⟨_,_,right⟩ := ok_bind step
    obtain ⟨_,single,pair⟩ := ok_bind right
    rw [E.one,eval.eq_4] at single
    obtain ⟨y,_,made⟩ := ok_bind single
    cases made
    exact False.elim (cannot_append pair)

theorem positive_collect {lib s name source t body} (input : Positive lib s source) :
    Positive lib s (collect name source t body) := by
  intro y run
  rw [collect,flat,eval.eq_8] at run
  obtain ⟨_,value,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  obtain ⟨_,_,loop⟩ := ok_bind rest
  have empty := (collect_empty loop).1
  rw [empty] at value
  exact input _ value

theorem positive_default {lib s env source k t body} (src : eval lib s env source = .ok (.many k t [])) :
    eval lib s env (.cond (empty source) (.one .seq body) source) ≠ .ok (.many k t []) := by
  intro h
  have condition : eval lib s env (empty source) = .ok (.b true) := by
    simp [empty,E.size,E.eq,E.n,eval.eq_1,eval.eq_4,eval.eq_5,src,Unary.apply,Binary.apply,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [eval.eq_6,condition] at h
  change eval lib s env (.one .seq body) = _ at h
  rw [E.one,eval.eq_4] at h
  obtain ⟨_,_,q⟩ := ok_bind h
  cases q

end Rule.Deal.Evidence
