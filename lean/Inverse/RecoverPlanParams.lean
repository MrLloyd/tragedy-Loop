import Inverse.RecoverPlanChoice

namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence
open PlanCoverage CastingPlan

set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

variable {r : Row} {m y : String} {x : List String} {b : Option Nat} {a z : Option String}
  {rs : List (String × Bool)}

abbrev locals : Row := [("_单位",.b true)]
abbrev Passed (r : Row) (e : E) := eval paramLib (validView r) locals e = .ok (.b true)

/-- 每个条件附参在且仅在适用时提供。 -/
theorem requires {k e} (valid : Valid r) (mem : (k,e) ∈ conditions) :
    Passed r (e.eq (present (ex k))) := by
  have ok := params_pass valid
  unfold paramsOK at ok
  have req := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨0,rfl⟩)
  exact checked_each req _ (List.mem_map.mpr ⟨(k,e),mem,rfl⟩)

theorem required {k e t} {f : α → V} {o : Option α} (valid : Valid r)
    (mem : (k,e) ∈ conditions) (look : (validView r).now.lookup ("extra." ++ k) = some (optV t f o)) :
    eval paramLib (validView r) locals e = .ok (.b o.isSome) := by
  obtain ⟨_,left,right⟩ := equal_values (requires valid mem)
  rw [← right] at left
  rw [left]
  cases o <;> simp only [ex,present,eval.eq_4,field_now look] <;> rfl

theorem applicable {k e t} {f : α → V} {u : α}
    (look : (validView r).now.lookup ("extra." ++ k) = some (optV t f (some u)))
    (ok : Passed r (hasValue k e)) : Passed r e := by
  have on : Passed r (present (ex k)) := by
    unfold Passed
    rw [present,ex,eval.eq_4,field_now look];rfl
  unfold Passed hasValue imp at ok
  rw [Death.eval_cond on] at ok
  exact ok

theorem owns_eq (h : Fields r m y x b a z) (id : String) :
    eval paramLib (validView r) locals (owns id) = .ok (.b (x.contains id)) := by
  simp [owns,E.has,rule,E.key,eval.eq_5,eval.eq_1,field_now h.order,Binary.apply,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem count (valid : Valid r) (h : Fields r m y x b a z) : Count x b := by
  have req := required (k := "b") (e := owns "FS.R5") valid
    (List.mem_iff_getElem?.mpr ⟨0,rfl⟩) h.amount
  rw [owns_eq h] at req
  simp only [Except.ok.injEq,V.b.injEq] at req
  cases b with
  | none =>
    have miss : "FS.R5" ∉ x := by simpa using req
    simp [Count,miss]
  | some n =>
    have ok := params_pass valid
    unfold paramsOK at ok
    have amt : Passed r amountOK := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
    have bound := applicable (k := "b") h.amount amt
    simp [Passed,le,Casting.get,ex,eval.eq_5,eval.eq_1,E.n,field_now h.amount,optV,Binary.apply,
      Bind.bind,Except.bind,Pure.pure,Except.pure] at bound
    rw [Count,if_pos (List.contains_iff_mem.mp req)]
    exact ⟨_,rfl,bound⟩

theorem alternate (valid : Valid r) (h : Fields r m y x b a z)
    (table : Decoded r rules Constants.ruleRowT ruleRow rs) :
    Alternate (ys rs) y x z := by
  have req := required (k := "y2") (e := owns "WM.R11") valid
    (List.mem_iff_getElem?.mpr ⟨6,rfl⟩) h.alternate
  rw [owns_eq h] at req
  simp only [Except.ok.injEq,V.b.injEq] at req
  cases z with
  | none =>
    have miss : "WM.R11" ∉ x := by simpa using req
    simp [Alternate,miss]
  | some v2 =>
    have ok := params_pass valid
    unfold paramsOK at ok
    have use := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨5,rfl⟩)
    have pass := applicable (k := "y2") h.alternate use
    have num (env : Row) :
        eval paramLib (validView r) env (get (ex "y2") (f "y")) = .ok (.key "规则" v2) := by
      rw [Casting.get,eval.eq_5,ex,field_now (name := "extra." ++ "y2") h.alternate,
        field_now h.mainKey];rfl
    have ne := checked_each pass _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
    simp [neg,no,E.eq,eval.eq_4,eval.eq_5,num,field_now h.mainKey,Binary.apply,
      Unary.apply,Bind.bind,Except.bind] at ne
    have test := checked_each pass _ (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
    have mem := match_rule (main := true) (name := "另主线") (who := get (ex "y2") (f "y"))
      table (param_rules _ _) (fun _ _ => num _) test
    have my : v2 ∈ ys rs := List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,rfl⟩,rfl⟩
    rw [Alternate,if_pos (List.contains_iff_mem.mp req)]
    exact ⟨v2,my,ne,rfl⟩

theorem addition {given} (valid : Valid r) (h : Fields r m y x b a z)
    (table : Decoded r supplied roleT suppliedRow given) : Addition x given a := by
  cases a with
  | none => exact .inl rfl
  | some k =>
    have req := required (k := "added") (e := needsAdded) valid
      (List.mem_iff_getElem?.mpr ⟨7,rfl⟩) h.addition
    have has := (checked_both (b := _) req).1
    rw [owns_eq h] at has
    have ok := params_pass valid
    unfold paramsOK at ok
    have use := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨6,rfl⟩)
    obtain ⟨allow,fresh⟩ := checked_both (applicable (k := "added") h.addition use)
    have num : eval paramLib (validView r) locals (get (ex "added") (role "平民")) =
        .ok (.key "身份" k) := by
      rw [Casting.get,eval.eq_5,ex,field_now (name := "extra." ++ "added") h.addition,
        role,E.key,eval.eq_1];rfl
    simp [E.has,klist,eval.eq_5,eval.eq_1,num,Binary.apply,Bind.bind,Except.bind,
      Pure.pure,Except.pure,List.contains_iff_mem] at allow
    simp [no,E.has,eval.eq_4,eval.eq_5,param_supplied,supplied_raw table,num,Binary.apply,
      Unary.apply,Bind.bind,Except.bind,List.contains_iff_mem] at fresh
    exact .inr ⟨List.contains_iff_mem.mp (V.b.inj (Except.ok.inj has)),k,
      by simpa using allow,fresh,rfl⟩

end Inverse.RecoverPlan
