import Protagonist.ModuleAnyOf
import Protagonist.ModuleCurrent

/-! 规则语法中按原顺序平接结果及保留元素。对每个输入，累计列
    只含此前结果；调用者逐项提供真实环境上的求值。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Casting Rule.Machine Rule.Space.Safety
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

variable {α : Type} {lib : Library} {snap : Snapshot} {env : Row}
  {name : String} {t u : Ty} {src test body : E} {xs : List α}
  {pack : α → V} {emit : α → List V} {f : α → Bool}

theorem flat_eval (ne : "累计." ++ name ≠ name)
    (read : eval lib snap env src = .ok (.many .seq t (xs.map pack)))
    (run : ∀ x ∈ xs, ∀ vs,
      iter lib snap env name body (.many .seq u vs) (pack x) = .ok (.many .seq u (emit x))) :
    eval lib snap env (flat name src u body) = .ok (.many .seq u (xs.flatMap emit)) := by
  rw [flat,eval.eq_8,read,E.empty,eval.eq_1]
  suffices all : ∀ vs, (xs.map pack).foldlM (iter lib snap env name ((acc name).cat body))
      (.many .seq u vs) = .ok (.many .seq u (vs ++ xs.flatMap emit)) from all []
  clear read
  induction xs with
  | nil => intro vs;simp; rfl
  | cons x xs ih =>
    intro vs
    have one : iter lib snap env name ((acc name).cat body) (.many .seq u vs) (pack x) =
        .ok (.many .seq u (vs ++ emit x)) := by
      have step := run x List.mem_cons_self vs
      simp only [iter,E.cat,eval.eq_5,acc,v,eval.eq_2,List.lookup_cons,need,
        show ("累计." ++ name == name) = false by simp [ne],beq_self_eq_true] at step ⊢
      rw [step];rfl
    rw [List.map_cons,List.foldlM_cons,one,List.flatMap_cons,← List.append_assoc]
    exact ih (fun y m => run y (List.mem_cons_of_mem _ m)) _

theorem keep_eval (ne : "累计." ++ name ≠ name)
    (read : eval lib snap env src = .ok (.many .seq t (xs.map pack)))
    (run : ∀ x ∈ xs, ∀ vs,
      iter lib snap env name test (.many .seq t vs) (pack x) = .ok (.b (f x)))
    (typed : ∀ x ∈ xs, (pack x).ty = t) :
    eval lib snap env (keep name src t test) = .ok (.many .seq t ((xs.filter f).map pack)) := by
  have eq : (xs.filter f).map pack = xs.flatMap (fun x => if f x then [pack x] else []) := by
    clear read run typed
    induction xs with
    | nil => rfl
    | cons x xs ih => cases tag : f x <;> simp [tag,List.filter_cons,ih]
  rw [eq,keep]
  apply flat_eval ne read
  intro x m vs
  have cond := run x m vs
  unfold iter at cond ⊢
  rw [Death.eval_cond cond]
  split
  · rw [E.one,eval.eq_4,v,eval.eq_2]
    simp [List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,
      V.pack,arrange,typed _ m]
  · rw [E.empty,eval.eq_1];rfl

theorem key_rows {us k} (all : Elements us (.key k)) :
    ∃ xs : List String, us = xs.map (V.key k) := by
  induction us with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨a,rfl⟩ := typed_key (all x List.mem_cons_self)
    obtain ⟨ys,rfl⟩ := ih (fun y m => all _ (List.mem_cons_of_mem _ m))
    exact ⟨a::ys,rfl⟩

end Joint.ModuleSupport.Origin
