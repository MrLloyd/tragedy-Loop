import HistoryRules.Reads

/-! A2。限制读取只和字段名、时点及视图有关。中间写入保留冻结和历史。 -/
namespace HistoryRules.Frame
open Rule Rule.Machine

structure Agree (ks : Fields) (x y : Snapshot) : Prop where
  now : ∀ k ∈ ks, x.now.lookup k = y.now.lookup k
  frozen : ∀ k ∈ ks, x.frozen.lookup k = y.frozen.lookup k
  past : ∀ k ∈ ks, x.past.map (fun r => r.lookup k) = y.past.map (fun r => r.lookup k)

theorem snapshots {a ks s t} (r : Related a ks s t) :
    Agree ks (snapshot s) (snapshot t) := by
  refine ⟨r.now,r.now,?_⟩
  intro k hk
  simpa only [snapshot,List.map_map,Function.comp_def] using r.past k hk

private theorem visible (σ : Schema) (pt : Nat) (w : View) (k : String) (r : Row) :
    (visibleRow σ pt w r).lookup k = if (grant σ pt w k).isSome then r.lookup k else none := by
  unfold visibleRow
  induction r with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨j,v⟩ := x
    by_cases same : k = j
    · subst j
      by_cases q : (grant σ pt w k).isSome <;> simp [q,ih]
    · have miss : (k == j) = false := by simp [same]
      by_cases q : (grant σ pt w j).isSome <;> simp [q,ih,List.lookup_cons,miss]

private theorem history (σ : Schema) (pt : Nat) (k : String) (xs ys : List Row)
    (cols : xs.map (fun r => r.lookup k) = ys.map (fun r => r.lookup k)) :
    (xs.map (visibleRow σ pt .past)).mapM (fun r => need ("缺历史字段 " ++ k) (r.lookup k)) =
    (ys.map (visibleRow σ pt .past)).mapM (fun r => need ("缺历史字段 " ++ k) (r.lookup k)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at cols
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at cols
      simp only [List.map_cons,List.mapM_cons,visible,cols.1,ih ys cols.2]

theorem read_eq {ks x y} (q : Agree ks x y) (σ : Schema) (pt : Nat) (w : View) (k : String)
    (hk : k ∈ ks) : readAt (restrict σ pt x) w k = readAt (restrict σ pt y) w k := by
  cases w with
  | now => simp only [readAt,restrict,visible,q.now k hk]
  | frozen => simp only [readAt,restrict,visible,q.frozen k hk]
  | past => simp only [readAt,restrict,history σ pt k _ _ (q.past k hk)]

theorem restrict_eval {ks x y} (q : Agree ks x y) (p : Program) (pt : Nat) (env : Row) (e : E)
    (used : deps (index p.library) e ⊆ ks) :
    eval p.library (restrict p.schema pt x) env e = eval p.library (restrict p.schema pt y) env e :=
  eval_eq _ _ _ (fun w k h => read_eq q _ _ w k (used h))

theorem install_match {ks x y} (q : Agree ks x y) {σ pt xs u}
    (ok : install σ pt x xs = .ok u) : ∃ v, install σ pt y xs = .ok v ∧ Agree ks u v := by
  induction xs generalizing x y with
  | nil => cases ok; exact ⟨y,rfl,q⟩
  | cons a tail ih =>
    obtain ⟨k,v⟩ := a
    rw [install] at ok ⊢
    split at ok
    · contradiction
    rename_i unique
    rw [if_neg unique]
    by_cases valid : allow σ pt k = some v.ty ∧ v.valid = true
    · simp only [put,if_pos valid] at ok ⊢
      refine ih ?_ ok
      refine ⟨?_,q.frozen,q.past⟩
      intro j hj
      by_cases hjk : j = k
      · subst j
        simp [overwrite]
      · exact (overwrite_other x.now k j v hjk).trans
          ((q.now _ hj).trans (overwrite_other y.now k j v hjk).symm)
    · simp only [put,if_neg valid] at ok
      contradiction

theorem record_match {a ks s t} (r : Related a ks s t) {x y} (q : Agree ks x y) (l ms pc) :
    Related a ks (record s l ms x.now pc) (record t l ms y.now pc) := by
  refine ⟨rfl,q.now,?_,?_⟩
  · intro k hk
    simp only [record,List.map_append,List.map_cons,List.map_nil,r.past k hk,q.now k hk]
  · intro i hi
    have h := r.msgs i hi
    simp only [observe,Nat.le_refl,if_true,List.take_length,Option.some.injEq] at h
    rw [record_project,record_project,h]

end HistoryRules.Frame
