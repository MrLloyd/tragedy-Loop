import Rules.ProgressForce
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety

theorem checked_both {lib s env a b}
    (run : eval lib s env (both a b) = .ok (.b true)) :
    eval lib s env a = .ok (.b true) ∧ eval lib s env b = .ok (.b true) := by
  obtain ⟨flag,h⟩ := cond_bit run
  rw [both,Death.eval_cond h] at run
  cases flag
  · simp [E.b,eval.eq_1,Pure.pure,Except.pure] at run
  · exact ⟨h,run⟩

theorem checked_each {lib s env es}
    (run : eval lib s env (every es) = .ok (.b true)) :
    ∀ e ∈ es, eval lib s env e = .ok (.b true) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨h,t⟩ := checked_both (a := e) (b := every es) run
    intro x m
    rcases List.mem_cons.mp m with rfl|tail
    · exact h
    · exact ih t x tail

def validView (r : Row) := restrict Casting.schema 0 ⟨r,[],[],[]⟩
def checks := after Casting.library "F2.Valid"

theorem validator_results {lib s env regs}
    (run : eval lib s env (firstProblem regs) = .ok (.null problemT)) :
    ∀ q ∈ regs, ∃ locals t, eval lib s locals (expr q.1) = .ok (.null t) := by
  induction regs generalizing env with
  | nil => simp
  | cons pair regs ih =>
    obtain ⟨name,e⟩ := pair
    change eval lib s env (.bind "诊断" (expr name)
      (.cond (present (v "诊断")) (v "诊断") (firstProblem regs))) = _ at run
    rw [eval.eq_7] at run
    obtain ⟨answer,one,rest⟩ := ok_bind run
    cases answer <;>
      simp only [present,v,eval.eq_6,eval.eq_4,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,
        Unary.apply,Bind.bind,Except.bind,if_true,Bool.false_eq_true,if_false] at rest <;> try contradiction
    case just => cases rest
    intro q h
    rcases List.mem_cons.mp h with rfl|tail
    · exact ⟨_,_,one⟩
    · exact ih rest _ tail

theorem passed {r} (valid : Valid r) :
    ∀ q ∈ validators, ∃ locals t, eval checks (validView r) locals (expr q.1) = .ok (.null t) := by
  have run := valid.2
  unfold query at run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨⟨d,lib⟩,root,rest⟩ := ok_bind run
  have found : need ("无根 " ++ "F2.Valid") (locate "F2.Valid" Casting.library) =
      .ok (⟨"F2.Valid","未定",.opt textT,verdictT,firstProblem validators⟩,checks) := rfl
  rw [found] at root
  cases root
  simp only [V.valid,V.ty,bne_self_eq_false,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,if_false,pure_bind] at rest
  obtain ⟨_,e,exit⟩ := ok_bind rest
  split at exit <;> try contradiction
  cases exit
  exact validator_results e

def mandatory (test : E) (name : String) :=
  E.cond test pass (problem (txt "冲突") (txt name))

theorem checked_test {r k f x} (valid : Valid r)
    (mem : (k,mandatory x f) ∈ validators) (wire : Linked checks k "_单位" (mandatory x f)) :
    eval (after checks k) (validView r) [("_单位",.b true)] x = .ok (.b true) := by
  obtain ⟨locals,t,run⟩ := passed valid _ mem
  change eval checks (validView r) locals (expr k) = _ at run
  rw [unit_call wire,mandatory] at run
  obtain ⟨b,h⟩ := cond_bit run
  rw [Death.eval_cond h] at run
  cases b
  · rw [if_neg (by decide),problem,eval.eq_4] at run
    obtain ⟨_,_,z⟩ := ok_bind run
    cases z
  · exact h

theorem mandatory_checks {r} (valid : Valid r) :
    eval (after checks "F2.选择") (validView r) [("_单位",.b true)] selectionOK = .ok (.b true) ∧
    eval (after checks "F2.日历") (validView r) [("_单位",.b true)] calendarOK = .ok (.b true) := by
  exact ⟨checked_test (k := "F2.选择") (f := "Y/X") valid
      (List.mem_iff_getElem?.mpr ⟨7,rfl⟩) ⟨_,_,rfl,rfl,rfl⟩,
    checked_test (k := "F2.日历") (f := "日历") valid
      (List.mem_iff_getElem?.mpr ⟨9,rfl⟩) ⟨_,_,rfl,rfl,rfl⟩⟩

end Rule.Progress
