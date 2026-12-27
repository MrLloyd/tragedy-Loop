import Rules.DealSafetyRows
namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety

private theorem every_rows {lib s env name test} {xs : List V} {ok : V → Bool}
    (one : ∀ x ∈ xs,
      eval lib s ((name,x)::("累计." ++ name,.b true)::env) test = .ok (.b (ok x))) (start : Bool) :
    xs.foldlM (fun z x => eval lib s ((name,x)::("累计." ++ name,z)::env)
      (both (acc name) test)) (.b start) = .ok (.b (start && xs.all ok)) := by
  have ne : ("累计." ++ name == name) = false := by
    apply Bool.eq_false_iff.mpr
    intro eq
    have z := congrArg String.length (beq_iff_eq.mp eq)
    simp at z
    exact (by decide : "累计.".length ≠ 0) z
  induction xs generalizing start with
  | nil => simp [List.foldlM]; rfl
  | cons x xs ih =>
    have headEq : eval lib s ((name,x)::("累计." ++ name,.b start)::env)
        (both (acc name) test) = .ok (.b (start && ok x)) := by
      cases start <;> simp [acc,v,both,E.b,eval.eq_6,eval.eq_2,eval.eq_1,List.lookup_cons,ne,
        need,Bind.bind,Except.bind,Pure.pure,Except.pure,one x (by simp)]
    rw [List.foldlM_cons,headEq,List.all_cons,← Bool.and_assoc]
    exact ih (fun y h => one _ (by simp [h])) _

theorem all_rows {lib s env name source t test xs} {ok : V → Bool}
    (input : eval lib s env source = .ok (.many .seq t xs))
    (one : ∀ x ∈ xs,
      eval lib s ((name,x)::("累计." ++ name,.b true)::env) test = .ok (.b (ok x))) :
    eval lib s env (allOf name source test) = .ok (.b (xs.all ok)) := by
  rw [allOf,eval.eq_8,input,E.b,eval.eq_1]
  simpa only [Bool.true_and] using every_rows one true

def agrees : V → V → Bool
  | .pair a b, .pair x y => if a == x then b == y else true
  | _, _ => false

theorem compatible_rows {lib s xs env name}
    (held : env.lookup name = some (.many .seq locT xs)) (typed : Elements xs locT)
    (fresh : name ≠ "指令一" ∧ name ≠ "累计.指令一") :
    eval lib s env (compatible (v name)) = .ok (.b (xs.all fun a => xs.all (agrees a))) := by
  unfold compatible
  refine all_rows (t := locT) ?_ ?_
  · simp [v,eval.eq_2,held,need]
  intro x hx
  obtain ⟨a,b,rfl,_,_⟩ := typed_pair (typed x hx)
  refine all_rows (t := locT) ?_ ?_
  · have n1 : (name == "指令一") = false := by simp [fresh.1]
    have n2 : (name == "累计.指令一") = false := by simp [fresh.2]
    simp [v,eval.eq_2,List.lookup_cons,held,need,n1,n2]
  intro y hy
  obtain ⟨u,w,rfl,_,_⟩ := typed_pair (typed y hy)
  by_cases same : a = u <;>
    simp [imp,v,E.eq,E.first,E.second,E.b,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,
      List.lookup_cons,need,agrees,Unary.apply,Binary.apply,Bind.bind,Except.bind,
      Pure.pure,Except.pure,same]

def Consistent (xs : List V) :=
  ∀ a b c, V.pair a b ∈ xs → V.pair a c ∈ xs → b = c

theorem agrees_iff {xs} (typed : Elements xs locT) :
    (xs.all fun a => xs.all (agrees a)) = true ↔ Consistent xs := by
  simp only [List.all_eq_true]
  constructor
  · intro ok a b c first second
    simpa [agrees] using ok _ first _ second
  · intro ok x hx y hy
    obtain ⟨a,b,rfl,_,_⟩ := typed_pair (typed x hx)
    obtain ⟨u,w,rfl,_,_⟩ := typed_pair (typed y hy)
    by_cases same : a = u
    · subst u
      simp [agrees,ok _ _ _ hx hy]
    · simp [agrees,same]

theorem compatible_iff {lib s xs} (typed : Elements xs locT) :
    eval lib s [("直接",.many .seq locT xs)] (compatible (v "直接")) = .ok (.b true) ↔
      ∀ a b c, V.pair a b ∈ xs → V.pair a c ∈ xs → b = c := by
  rw [compatible_rows (by rfl) typed (by decide)]
  simpa [Consistent] using agrees_iff typed

end Rule.Deal.Evidence
