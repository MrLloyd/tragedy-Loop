import Inverse.RecoverPlanTables

namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence
open PlanCoverage CastingPlan

set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

variable {r : Row} {m y : String} {x : List String} {b : Option Nat} {a z : Option String}
  {rs : List (String × Bool)}

abbrev paramLib := after checks "F2.附参"

theorem select_rules (s : Snapshot) (env : Row) :
    eval candidates s env rules = eval Casting.library s [] rules := by
  simp only [rules,expr,eval.eq_9,E.b,eval.eq_1]; rfl

theorem param_rules (s : Snapshot) (env : Row) :
    eval paramLib s env rules = eval Casting.library s [] rules := by
  simp only [rules,expr,eval.eq_9,E.b,eval.eq_1]; rfl

theorem param_supplied (s : Snapshot) (env : Row) :
    eval paramLib s env supplied = eval Casting.library s [] supplied := by
  simp only [supplied,expr,eval.eq_9,E.b,eval.eq_1]; rfl

/-- 在已解码的同一目录中恢复一个指定类别、指定编号的规则。 -/
theorem match_rule {lib : Library} {name key : String} {main : Bool} {env : Row} {who : E}
    (table : Decoded r rules Constants.ruleRowT ruleRow rs)
    (link : eval lib (validView r) env rules = eval Casting.library (validView r) [] rules)
    (value : ∀ v p, eval lib (validView r) ((name,v)::("累计." ++ name,p)::env) who =
      .ok (.key "规则" key))
    (test : eval lib (validView r) env (anyOf name rules
      (both (if main then isY (v name) else no (isY (v name))) ((ruleId (v name)).eq who))) =
      .ok (.b true)) : (key,main) ∈ rs := by
  obtain ⟨raw,ev,good,decoded⟩ := table
  obtain ⟨_,_,row,prev,read,mem,pass⟩ := any_witness test
  rw [link,ev] at read
  cases read
  obtain ⟨u,hu,entry⟩ := decode_mem decoded mem
  obtain ⟨_,_,rfl,_,row⟩ := typed_pair (good row mem)
  obtain ⟨_,_,rfl,tag,tail⟩ := typed_pair row
  obtain ⟨_,_,rfl,kind,_⟩ := typed_pair tail
  obtain ⟨id,rfl⟩ := typed_key tag
  obtain ⟨flag,rfl⟩ := typed_bit kind
  change Except.ok (id,flag) = _ at entry
  cases entry
  obtain ⟨sign,eq⟩ := checked_both pass
  obtain ⟨_,left,right⟩ := equal_values eq
  rw [value] at right
  cases right
  simp only [ruleId,v,E.first,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,
    beq_self_eq_true,need,Unary.apply,Bind.bind,Except.bind] at left
  cases left
  cases main <;> cases flag <;> try exact hu
  all_goals simp [isY,no,v,E.first,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,
    need,Unary.apply,Bind.bind,Except.bind] at sign

theorem main_mem (valid : Valid r) (h : Fields r m y x b a z)
    (table : Decoded r rules Constants.ruleRowT ruleRow rs) : y ∈ ys rs := by
  have ok := (mandatory_checks valid).1
  unfold selectionOK at ok
  have test := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
  have mem := match_rule (main := true) (name := "检查主线") (who := f "y")
    table (select_rules _ _) (fun _ _ => field_now h.mainKey) test
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,rfl⟩,rfl⟩

theorem ordered (valid : Valid r) (h : Fields r m y x b a z)
    (table : Decoded r rules Constants.ruleRowT ruleRow rs) : Ordered m (xs rs) x := by
  have ok := (mandatory_checks valid).1
  unfold selectionOK at ok
  refine ⟨?_,?_,?_⟩
  · have test := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨0,rfl⟩)
    obtain ⟨_,left,right⟩ := equal_values test
    simp only [E.size,eval.eq_4,field_now h.order,Bind.bind,Except.bind,Unary.apply,
      List.length_map] at left
    cases left
    have fs : eval (after checks "F2.选择") (validView r) [("_单位",.b true)] (moduleIs "FS") =
        .ok (.b (m == "FS")) := by
      simp [moduleIs,E.eq,E.key,eval.eq_5,eval.eq_1,field_now h.modKey,Binary.apply,
        Bind.bind,Except.bind,Pure.pure,Except.pure]
      rw [Bool.eq_iff_iff]; simp
    rw [Death.eval_cond fs] at right
    by_cases hm : m = "FS" <;>
      simpa [hm,E.n,eval.eq_1,Pure.pure,Except.pure] using right.symm
  · have test := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
    have distinct := Ledger.distinct_seq (field_now h.order) test
    exact List.Pairwise.imp (fun _ eq => by subst_vars; contradiction) (List.pairwise_map.mp distinct)
  · have test := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨3,rfl⟩)
    obtain ⟨_,_,read,each⟩ := all_witness test
    rw [field_now h.order] at read
    cases read
    intro key mem
    have witness := each (.key "规则" key) (List.mem_map.mpr ⟨key,mem,rfl⟩)
    have hit := match_rule (main := false) (name := "检查副线") (who := v "副线号")
      (key := key) table (select_rules _ _) (fun _ _ => by rw [v,eval.eq_2]; rfl) witness
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hit,rfl⟩,rfl⟩

end Inverse.RecoverPlan
