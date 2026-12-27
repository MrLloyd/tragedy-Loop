import Rules.AgreeForced
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting

def OneGood (P : V → Prop) (factor : V) :=
  ∃ t xs, factor = .many .seq t xs ∧ ∃ x ∈ xs, P x
def AllGood (P : V → Prop) (row : V) :=
  ∃ t xs, row = .many .seq t xs ∧ ∀ x ∈ xs, P x

theorem product_has {lib s env factors t out} (P : V → Prop)
    (each : ∀ rows, eval lib s env factors = .ok rows → ∀ z, Has z rows → OneGood P z)
    (run : eval lib s env (Joint.product t factors) = .ok out) : OneGood (AllGood P) out := by
  rw [Joint.product,eval.eq_8] at run
  obtain ⟨_,e,r⟩ := ok_bind run
  split at r <;> try contradiction
  obtain ⟨_,ini,loop⟩ := ok_bind r
  refine accumulates (OneGood (AllGood P)) ?_ loop ?_
  · rw [E.one,eval.eq_4,E.empty,eval.eq_1] at ini
    cases ini
    exact ⟨_,_,rfl,_,List.mem_cons_self ..,_,[],rfl,by simp⟩
  intro a x b h prev step
  obtain ⟨k,xs,rfl,y,hy,good⟩ := each _ e x ⟨_,_,_,rfl,h⟩
  obtain ⟨m,rs,rfl,z,hz,u,vs,rfl,all⟩ := prev
  obtain ⟨_,_,_,src,rfl,generate,_⟩ := flat_trace step
  simp only [v,eval.eq_2,List.lookup_cons,need] at src
  cases src
  obtain ⟨_,⟨_,_,_,inner⟩,outer⟩ := generate _ hz
  unfold collect at inner
  obtain ⟨_,_,_,inList,eq,make,_⟩ := flat_trace inner
  simp [v,eval.eq_2,List.lookup_cons,need] at inList
  obtain ⟨rfl,rfl⟩ := inList
  cases eq
  obtain ⟨_,⟨_,_,_,singleton⟩,inside⟩ := make y hy
  rw [E.one,eval.eq_4] at singleton
  obtain ⟨_,app,endEq⟩ := ok_bind singleton
  simp [v,E.cat,E.one,eval.eq_5,eval.eq_4,eval.eq_2,List.lookup_cons,need,
    Bind.bind,Except.bind,Binary.apply,Unary.apply,arrange] at app
  cases app
  cases endEq
  refine ⟨_,_,rfl,_,outer (inside (List.mem_cons_self ..)),_,_,rfl,?_⟩
  intro i hi
  rcases List.mem_append.mp hi with old|last
  · exact all _ old
  · rw [List.mem_singleton] at last
    exact last.symm ▸ good

theorem survives {lib s env name src t test out x}
    (run : eval lib s env (keep name src t test) = .ok out)
    (inRows : ∃ rows, eval lib s env src = .ok rows ∧ Has x rows)
    (trueHere : ∀ p, eval lib s ((name,x)::("累计." ++ name,p)::env) test = .ok (.b true)) :
    Has x out := by
  unfold keep at run
  obtain ⟨_,_,_,input,rfl,each,_⟩ := flat_trace run
  obtain ⟨_,hit,_,_,_,eq,m⟩ := inRows
  rw [input] at hit
  cases hit
  cases eq
  obtain ⟨_,⟨_,_,_,generated⟩,here⟩ := each _ m
  rw [eval.eq_6,trueHere] at generated
  simp only [Bind.bind,Except.bind,if_true,E.one,eval.eq_4,v,eval.eq_2,List.lookup_cons,
    beq_self_eq_true,need] at generated
  cases generated
  exact ⟨_,_,_,rfl,here (List.mem_cons_self ..)⟩

end Rule.Agree
