import Rules.ProgressRows
namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost

/-- 对实装 fold 的双向追踪。记录产生某项的输入行，也记录每个输入行产生的全部输出项。 -/
def Produced (lib : Library) (s : Snapshot) (env : Row) (name : String) (body : E)
    (x : V) (ys : List V) :=
  ∃ prev k t, eval lib s ((name,x)::("累计." ++ name,prev)::env) body = .ok (.many k t ys)

private theorem trace_rows {lib s env name body t out} {xs zs : List V}
    (run : xs.foldlM (fun z x => eval lib s ((name,x)::("累计." ++ name,z)::env)
      ((acc name).cat body)) (.many .seq t zs) = .ok out) :
    ∃ ys, out = .many .seq t (zs ++ ys) ∧
      (∀ x ∈ xs, ∃ vs, Produced lib s env name body x vs ∧ vs ⊆ ys) ∧
      (∀ y ∈ ys, ∃ x ∈ xs, ∃ vs, Produced lib s env name body x vs ∧ y ∈ vs) := by
  induction xs generalizing zs with
  | nil =>
    cases run
    exact ⟨[],by simp⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,step,rest⟩ := ok_bind run
    rw [E.cat,eval.eq_5] at step
    obtain ⟨_,prior,h⟩ := ok_bind step
    have ne : ("累计." ++ name == name) = false := by
      apply Bool.eq_false_iff.mpr
      intro eq
      have z := congrArg String.length (beq_iff_eq.mp eq)
      simp at z
      exact (by decide : "累计.".length ≠ 0) z
    simp only [acc,v,eval.eq_2,List.lookup_cons,ne,beq_self_eq_true,need] at prior
    cases prior
    obtain ⟨u,one,pair⟩ := ok_bind h
    cases u <;> try contradiction
    case many k typ vs =>
      cases pair
      obtain ⟨ys,e,a,b⟩ := ih (zs := zs ++ vs) rest
      have row : Produced lib s env name body x vs := ⟨_,_,_,one⟩
      refine ⟨vs ++ ys,by simp [e],?_,?_⟩
      · intro i h
        rcases List.mem_cons.mp h with rfl|mem
        · exact ⟨_,row,fun _ m => List.mem_append_left _ m⟩
        obtain ⟨ws,good,sub⟩ := a i mem
        exact ⟨_,good,fun _ m => List.mem_append_right _ (sub m)⟩
      · intro q h
        rcases List.mem_append.mp h with left|right
        · exact ⟨x,List.mem_cons_self ..,_,row,left⟩
        obtain ⟨i,seen,ws,good,has⟩ := b q right
        exact ⟨i,List.mem_cons_of_mem _ seen,_,good,has⟩

theorem flat_trace {lib s env name source t body out}
    (run : eval lib s env (flat name source t body) = .ok out) :
    ∃ a xs ys, eval lib s env source = .ok (.many .seq a xs) ∧ out = .many .seq t ys ∧
      (∀ x ∈ xs, ∃ vs, Produced lib s env name body x vs ∧ vs ⊆ ys) ∧
      (∀ y ∈ ys, ∃ x ∈ xs, ∃ vs, Produced lib s env name body x vs ∧ y ∈ vs) := by
  rw [flat,eval.eq_8] at run
  obtain ⟨_,value,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  rw [E.empty,eval.eq_1] at rest
  obtain ⟨_,q,rest⟩ := ok_bind rest
  cases q
  obtain ⟨ys,out,forward,backward⟩ := trace_rows (zs := []) rest
  exact ⟨_,_,ys,value,out,forward,backward⟩

theorem positive_flat {lib s env name source t body out k result}
    (run : eval lib s env (flat name source t body) = .ok (.many k result out))
    (pos : ∀ a, eval lib s env source ≠ .ok (.many .seq a []))
    (item : ∀ x, ¬ Produced lib s env name body x []) :
    out ≠ [] := by
  obtain ⟨a,xs,ys,e,eq,forward,_⟩ := flat_trace run
  cases eq
  intro empty
  cases xs with
  | nil => exact pos _ e
  | cons x xs =>
    obtain ⟨vs,row,sub⟩ := forward x (List.mem_cons_self ..)
    subst out
    have void : vs = [] := by simpa using sub
    subst vs
    exact item _ row

theorem positive_collection {lib s env name source t body k result}
    (pos : ∀ a, eval lib s env source ≠ .ok (.many .seq a [])) :
    eval lib s env (collect name source t body) ≠ .ok (.many k result []) := by
  intro run
  apply positive_flat run pos _ rfl
  rintro x ⟨prev,k,t,eq⟩
  rw [E.one,eval.eq_4] at eq
  obtain ⟨_,_,h⟩ := ok_bind eq
  cases h

end Rule.Deal.Evidence
