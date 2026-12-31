import Protagonist.ModuleCleanOps

/-! 符号检查按标量、集合和实际求值赖以取值的所有来源递归。
    条件分支只依赖被选结果。调用沿严格缩短的已验证函数库逐个转交。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Space.Safety Rule.Space.Cost
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def BoundValues (select : String → Bool) (env : Row) :=
  ∀ k v, env.lookup k = some v → checks select v = true

theorem BoundValues.cons {select env x} (h : BoundValues select env)
    (k : String) (ok : checks select x = true) : BoundValues select ((k,x)::env) := by
  intro a v hit
  by_cases eq : a = k
  · subst a
    simp at hit
    exact hit ▸ ok
  · have ne : (a == k) = false := by simp [eq]
    exact h a v (by simpa [List.lookup_cons,ne] using hit)

theorem fold_checks {select vs init final f}
    (input : List.all vs (checks select) = true) (start : checks select init = true)
    (step : ∀ r x u, checks select r = true → checks select x = true →
      f r x = (Except.ok u : Result V) → checks select u = true)
    (ev : List.foldlM f init vs = .ok final) : checks select final = true := by
  induction vs generalizing init with
  | nil => cases ev;exact start
  | cons x xs ih =>
    rw [List.foldlM_cons] at ev
    obtain ⟨_,a,b⟩ := ok_bind ev
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp input
    exact ih right (step _ _ _ start left a) b

theorem check_eval {select field call e snap lib env v}
    (syntaxOk : scan select field call e = true)
    (allText : select "文本" = true → ∀ k, select k = true)
    (read : ∀ w k, field w k = true → ∀ v, readAt snap w k = .ok v → checks select v = true)
    (calls : ∀ k d ds, call k = true → locate k lib = some (d,ds) →
      ∀ v, checks select v = true → ∀ u, eval ds snap [(d.arg,v)] d.body = .ok u →
      checks select u = true)
    (envOk : BoundValues select env) (ev : eval lib snap env e = .ok v) : checks select v = true := by
  induction e generalizing env v with
  | lit x => rw [eval] at ev;cases ev;exact syntaxOk
  | var k => rw [eval] at ev;exact envOk _ _ (need_hit ev)
  | field w k => rw [eval] at ev;exact read _ _ syntaxOk _ ev
  | un op x ih =>
    rw [eval] at ev
    obtain ⟨_,a,b⟩ := ok_bind ev
    exact checks_unary allText (ih syntaxOk envOk a) b
  | bin op x y ix iy =>
    rw [eval] at ev
    obtain ⟨_,a,b⟩ := ok_bind ev
    obtain ⟨_,c,d⟩ := ok_bind b
    rw [scan,Bool.and_eq_true,Bool.and_eq_true] at syntaxOk
    exact checks_binary syntaxOk.1.1 (ix syntaxOk.1.2 envOk a) (iy syntaxOk.2 envOk c) d
  | cond t x y _ ix iy =>
    rw [scan,Bool.and_eq_true] at syntaxOk
    rcases Event.Bound.cond_result ev with yes|no
    · exact ix syntaxOk.1 envOk yes
    · exact iy syntaxOk.2 envOk no
  | bind k x b ix ib =>
    rw [eval] at ev
    obtain ⟨_,a,b⟩ := ok_bind ev
    rw [scan,Bool.and_eq_true] at syntaxOk
    exact ib syntaxOk.2 (envOk.cons _ (ix syntaxOk.1 envOk a)) b
  | fold item acc xs z body ix iz ib =>
    rw [scan,Bool.and_eq_true,Bool.and_eq_true] at syntaxOk
    rw [eval] at ev
    obtain ⟨v,a,b⟩ := ok_bind ev
    cases v <;> try contradiction
    rename_i k t vs
    cases k <;> try contradiction
    obtain ⟨_,c,d⟩ := ok_bind b
    have all := ix syntaxOk.1.1 envOk a
    rw [checks_many] at all
    exact fold_checks all (iz syntaxOk.1.2 envOk c) (fun _ _ _ u v h =>
      ib syntaxOk.2 ((envOk.cons acc u).cons item v) h) d
  | call k x ix =>
    rw [scan,Bool.and_eq_true] at syntaxOk
    rw [eval] at ev
    obtain ⟨_,a,b⟩ := ok_bind ev
    split at b <;> try contradiction
    rename_i d ds loc
    exact calls k d ds syntaxOk.1 loc _ (ix syntaxOk.2 envOk a) _ b

end Joint.ModuleSupport.Delta
