import HistoryRules.Basic

/-! A1。解析引用时与 locate 同步取首个匹配项，每次仅进入更短的库。
    由库尾向前登记去重后的字段名，避免在多个引用处反复展开公式。 -/
namespace HistoryRules.Frame
open Rule Rule.Machine

abbrev Index := List (String × Fields)

def deps (idx : Index) (e : E) : Fields :=
  e.reads.map Prod.snd ++ e.links.flatMap (fun k => (idx.lookup k).getD [])

def index : Library → Index
  | [] => []
  | d :: ds =>
    let rest := index ds
    (d.key, compact (deps rest d.body)) :: rest

private theorem locate_fields {lib k d ds} (hit : locate k lib = some (d,ds)) :
    (index lib).lookup k = some (compact (deps (index ds) d.body)) := by
  induction lib with
  | nil => contradiction
  | cons x xs ih =>
    rw [locate] at hit
    split at hit
    · rename_i eq
      cases hit
      simp [index, List.lookup_cons, beq_iff_eq.mp eq]
    · rename_i ne
      have missing : (k == x.key) = false := by
        have diff : k ≠ x.key := fun e => ne (beq_iff_eq.mpr e.symm)
        simp [diff]
      simp only [index, List.lookup_cons, missing]
      exact ih hit

theorem expr_eq {s t : Snapshot} {lib : Library} (e : E) (env : Row)
    (direct : ∀ r ∈ e.reads, readAt s r.1 r.2 = readAt t r.1 r.2)
    (linked : ∀ k ∈ e.links, ∀ d ds, locate k lib = some (d,ds) →
      ∀ locals, eval ds s locals d.body = eval ds t locals d.body) :
    eval lib s env e = eval lib t env e := by
  induction e generalizing env with
  | lit | var => simp only [eval]
  | field w k => simp only [eval.eq_3, direct (w,k) (by simp [E.reads])]
  | un op x ih => rw [eval.eq_4, eval.eq_4, ih env direct linked]
  | bin op x y ix iy =>
    simp only [E.reads,E.links,List.forall_mem_append] at direct linked
    rw [eval.eq_5, eval.eq_5, ix env direct.1 linked.1, iy env direct.2 linked.2]
  | cond x y z ix iy iz =>
    simp only [E.reads,E.links,List.forall_mem_append] at direct linked
    rw [eval.eq_6, eval.eq_6, ix env direct.1.1 linked.1.1,
      iy env direct.1.2 linked.1.2, iz env direct.2 linked.2]
  | bind name x y ix iy =>
    simp only [E.reads,E.links,List.forall_mem_append] at direct linked
    simp only [eval.eq_7, ix env direct.1 linked.1, fun ys => iy ys direct.2 linked.2]
  | fold item acc xs z body ix iz ib =>
    simp only [E.reads,E.links,List.forall_mem_append] at direct linked
    simp only [eval.eq_8, ix env direct.1.1 linked.1.1, iz env direct.1.2 linked.1.2,
      fun ys => ib ys direct.2 linked.2]
  | call k x ih =>
    simp only [E.links,List.forall_mem_cons] at linked
    rw [eval.eq_9,eval.eq_9,ih env direct linked.2]
    cases h : locate k lib with
    | none => rfl
    | some pair =>
      obtain ⟨d,ds⟩ := pair
      simp only [linked.1 d ds h]

theorem eval_eq {s t : Snapshot} (lib : Library) (env : Row) (e : E)
    (agree : ∀ w k, k ∈ deps (index lib) e → readAt s w k = readAt t w k) :
    eval lib s env e = eval lib t env e := by
  apply expr_eq
  · intro r hr
    exact agree _ _ (List.mem_append_left _ (List.mem_map_of_mem hr))
  · intro k hk d ds hit locals
    apply eval_eq ds locals d.body
    intro w f hf
    apply agree
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,hk,?_⟩)
    rw [locate_fields hit]
    exact mem_compact.mpr hf
termination_by lib.length
decreasing_by exact locate_lt hit

end HistoryRules.Frame
