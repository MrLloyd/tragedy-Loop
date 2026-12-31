import Protagonist.ModuleCleanStatic

/-! 对真实程序的受权可读字段、冻结侧和既往侧保持分隔符约束。
    调用凭实际 locate 传入严格更短的库，不假设查表成功。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Space.Cost Rule.Space.Safety

def Good (v : V) := checks publishedSort v = true
def Stable (s : Snapshot) : Prop := BoundValues publishedSort s.now ∧
  BoundValues publishedSort s.frozen ∧ ∀ r ∈ s.past, BoundValues publishedSort r

theorem empty_bound : BoundValues publishedSort [] := by intro _ _ h;contradiction

theorem bound_restrict {s : Row} (ok : BoundValues publishedSort s) (σ p w) :
    BoundValues publishedSort (visibleRow σ p w s) := by
  intro k v hit
  cases eq : grant σ p w k with
  | none =>
    have pair := RawSupport.lookup_mem hit
    have valid := (read_scope pair).1
    rw [eq] at valid
    contradiction
  | some t =>
    rw [visible_lookup eq] at hit
    exact ok _ _ hit

theorem Stable.projection {s : Snapshot} (ok : Stable s) (σ p) : Stable (restrict σ p s) := by
  refine ⟨bound_restrict ok.1 _ _ _,bound_restrict ok.2.1 _ _ _,?_⟩
  intro r m
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
  exact bound_restrict (ok.2.2 _ mem) _ _ _

theorem Stable.read {s : Snapshot} (ok : Stable s) (w k v)
    (read : readAt s w k = .ok v) : Good v := by
  cases w with
  | now => exact ok.1 _ _ (need_hit read)
  | frozen => exact ok.2.1 _ _ (need_hit read)
  | past =>
    rw [readAt] at read
    obtain ⟨_,_,m⟩ := ok_bind read
    obtain ⟨xs,x,h⟩ := ok_bind m
    cases h
    rw [Good,checks_many]
    have each := ok.2.2
    clear ok read m
    generalize s.past = rs at x each
    induction rs generalizing xs with
    | nil => cases x; rfl
    | cons r rs ih =>
      rw [List.mapM_cons] at x
      obtain ⟨_,one,rest⟩ := ok_bind x
      obtain ⟨_,more,last⟩ := ok_bind rest
      cases last
      exact Bool.and_eq_true_iff.mpr ⟨each _ List.mem_cons_self k _ (need_hit one),
        ih _ more (fun r h => each r (List.mem_cons_of_mem _ h))⟩

theorem safe_library {s lib} (state : Stable s)
    (safe : List.all lib (fun d : Formula => checkedExpr d.body) = true) :
    ∀ k d ds, locate k lib = some (d,ds) → ∀ v, Good v → ∀ u,
      eval ds s [(d.arg,v)] d.body = .ok u → Good u := by
  induction lib with
  | nil => intro _ _ _ h;contradiction
  | cons d lib ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp safe
    intro k f tail h
    rw [locate] at h
    split at h
    · cases h
      intro v valid u e
      exact check_eval first (by intro eq;contradiction) (fun w k _ => state.read w k)
        (fun a b c _ => ih last a b c) (empty_bound.cons _ valid) e
    · exact ih last k f tail h

theorem safe_expr {s env e v} (state : Stable s)
    (safe : checkedExpr e = true) (input : BoundValues publishedSort env)
    (ev : eval Round.program.library s env e = .ok v) : Good v :=
  check_eval safe (by intro eq;contradiction) (fun w k _ => state.read w k)
    (fun a b c _ => safe_library state library_checked a b c) input ev

end Joint.ModuleSupport.Delta
