import Rules.ProgressChecks
import Rules.AgreeShape
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety

theorem read_acc {lib s env name item prev} :
    eval lib s ((name,item)::("累计." ++ name,prev)::env) (acc name) = .ok prev := by
  have ne : ("累计." ++ name == name) = false := by
    apply Bool.eq_false_iff.mpr
    intro eq
    have q := congrArg String.length (beq_iff_eq.mp eq)
    simp at q
    exact (by decide : "累计.".length ≠ 0) q
  simp [acc,v,eval.eq_2,List.lookup_cons,ne,need]

theorem any_witness {lib s env name query test}
    (run : eval lib s env (anyOf name query test) = .ok (.b true)) :
    ∃ t xs x pre, eval lib s env query = .ok (.many .seq t xs) ∧ x ∈ xs ∧
      eval lib s ((name,x)::("累计." ++ name,pre)::env) test = .ok (.b true) := by
  rw [anyOf,eval.eq_8] at run
  obtain ⟨_,input,fold⟩ := ok_bind run
  split at fold <;> try contradiction
  rename_i t xs
  rw [E.b,eval.eq_1] at fold
  refine ⟨t,xs,?_⟩
  refine Agree.accumulates (fun u => u = .b true → _) (by intro e; cases e) fold ?_ rfl
  intro prev x out mem ih step eq
  subst out
  obtain ⟨flag,old⟩ := cond_bit step
  rw [read_acc] at old
  cases old
  cases flag
  · rw [either,Death.eval_cond read_acc,if_neg (by decide)] at step
    exact ⟨x,.b false,input,mem,step⟩
  · exact ih rfl

private theorem all_aux {lib s env name test start} {xs : List V}
    (run : xs.foldlM (fun z x => eval lib s ((name,x)::("累计." ++ name,z)::env)
      (both (acc name) test)) start = .ok (.b true)) :
    start = .b true ∧ ∀ x ∈ xs,
      eval lib s ((name,x)::("累计." ++ name,.b true)::env) test = .ok (.b true) := by
  induction xs generalizing start with
  | nil => cases run; simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,rest⟩ := ok_bind run
    obtain ⟨rfl,after⟩ := ih rest
    obtain ⟨a,b⟩ := checked_both step
    rw [read_acc] at a
    cases a
    exact ⟨rfl,fun y m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ b) (after y)⟩

theorem all_witness {lib s env name query test}
    (run : eval lib s env (allOf name query test) = .ok (.b true)) :
    ∃ t xs, eval lib s env query = .ok (.many .seq t xs) ∧ ∀ x ∈ xs,
      eval lib s ((name,x)::("累计." ++ name,.b true)::env) test = .ok (.b true) := by
  rw [allOf,eval.eq_8] at run
  obtain ⟨_,input,fold⟩ := ok_bind run
  split at fold <;> try contradiction
  rw [E.b,eval.eq_1] at fold
  exact ⟨_,_,input,(all_aux fold).2⟩

theorem keep_witness {lib s env name query t test x out}
    (run : eval lib s env (keep name query t test) = .ok out) (mem : Has x out) :
    ∃ a xs prev, eval lib s env query = .ok (.many .seq a xs) ∧ x ∈ xs ∧
      eval lib s ((name,x)::("累计." ++ name,prev)::env) test = .ok (.b true) := by
  obtain ⟨a,xs,ys,input,eq,_,back⟩ := flat_trace run
  obtain ⟨_,_,_,r,m⟩ := mem
  rw [eq] at r
  cases r
  obtain ⟨item,seen,vs,⟨prev,k,u,produced⟩,has⟩ := back x m
  obtain ⟨flag,q⟩ := cond_bit produced
  rw [Death.eval_cond q] at produced
  cases flag
  · rw [if_neg (by decide),E.empty,eval.eq_1] at produced
    cases produced; contradiction
  · simp [E.one,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply] at produced
    rw [← produced.2.2,List.mem_singleton] at has
    subst x
    exact ⟨_,_,_,input,seen,q⟩

end Rule.Progress
