import Protagonist.ModuleReadNames

/-! 直接求解规则语法的任一成立和条件保留。任一成立在首个真值
    后不再求值右件，故归纳中只向右件传假累计值。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Machine Rule.Casting Rule.Space.Safety
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

def iter (lib : Library) (snap : Snapshot) (env : Row) (name : String) (body : E) (z x : V) :=
  eval lib snap ((name,x)::("累计." ++ name,z)::env) body

theorem iter_either {lib snap env name e} (ne : "累计." ++ name ≠ name)
    (x : V) (b : Bool) :
    iter lib snap env name (either (acc name) e) (.b b) x =
      if b then .ok (.b true) else iter lib snap env name e (.b false) x := by
  simp only [iter,either,acc,v,eval.eq_6,eval.eq_2,List.lookup_cons,
    show ("累计." ++ name == name) = false by simp [ne],beq_self_eq_true,need,E.b,eval.eq_1]
  cases b <;> rfl

theorem iter_any {lib snap env name e} {xs : List V} (ne : "累计." ++ name ≠ name)
    (f : V → Bool) (test : ∀ x ∈ xs, iter lib snap env name e (.b false) x = .ok (.b (f x)))
    (b : Bool) :
    xs.foldlM (iter lib snap env name (either (acc name) e)) (.b b) =
      .ok (.b (b || xs.any f)) := by
  induction xs generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,iter_either ne]
    have tail := ih (fun m mem => test m (List.mem_cons_of_mem _ mem))
    cases b
    · rw [if_neg (by decide : false ≠ true),test _ List.mem_cons_self]
      exact tail _
    · rw [if_pos rfl]
      exact tail true

theorem any_of {lib snap env name e u t xs} (ne : "累计." ++ name ≠ name)
    (read : eval lib snap env u = .ok (.many .seq t xs))
    (f : V → Bool) (test : ∀ x ∈ xs, iter lib snap env name e (.b false) x = .ok (.b (f x))) :
    eval lib snap env (anyOf name u e) = .ok (.b (xs.any f)) := by
  rw [anyOf,eval.eq_8,read,E.b,eval.eq_1]
  exact iter_any ne f test false

end Joint.ModuleSupport.Origin
