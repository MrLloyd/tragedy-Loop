import Model.Control
import Proof.Batch
import Proof.Algebra
namespace Forward

private theorem sortedUnique (xs ys : List String) (h : xs.Perm ys)
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp hx
      obtain ⟨c,d⟩ := List.pairwise_cons.mp hy
      by_cases e : x = y
      · subst y
        rw [ih ys (List.Perm.cons_inv h) b d]
      · have hxy := h.mem_iff.mp (List.mem_cons_self (a := x) (l := xs))
        have hyx := h.mem_iff.mpr (List.mem_cons_self (a := y) (l := ys))
        exact False.elim (e (String.le_antisymm (a y ((List.mem_cons.mp hyx).resolve_left (Ne.symm e)))
             (c x ((List.mem_cons.mp hxy).resolve_left e))))

theorem canonicalStrings {xs ys : List String} (h : xs.Perm ys) :
    xs.mergeSort (· ≤ ·) = ys.mergeSort (· ≤ ·) := by
  have sorted (as : List String) : (as.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    have a := List.sorted_mergeSort (le := fun a b : String => decide (a ≤ b))
      (by simp; exact fun _ _ _ => String.le_trans)
      (by simp; exact String.le_total) as
    simpa using a
  exact sortedUnique _ _ ((List.mergeSort_perm xs _).trans (h.trans (List.mergeSort_perm ys _).symm))
    (sorted _) (sorted _)

theorem effects_private_perm (f : Frozen) (c : Config) {rs : List Request} {ms : List Move}
    (hr : f.requests.Perm rs) (hm : f.moves.Perm ms) :
    f.backstage c = ({f with requests := rs,moves := ms} : Frozen).backstage c := by
  unfold Frozen.backstage
  dsimp only
  rw [canonicalStrings ((hr.map _).append (hm.map _))]

theorem commit_exec_perm (c : Config) (b : Board) (lim : Limits) (used : List Nat)
    (f : Frozen) {rs : List Request} (h : f.requests.Perm rs) :
    Frame.execute c b lim used (.submit f) =
      Frame.execute c b lim used (.submit {f with requests := rs}) := by
  simp only [Frame.execute,commit_perm c b lim h]

theorem commit_messages_perm (p : Core) (c : Config) (f : Frozen) (ap : Applied)
    {rs : List Request} {ms : List Move} (hr : f.requests.Perm rs) (hm : f.moves.Perm ms) :
    (p.applyCommit c f ap).2 = (p.applyCommit c {f with requests := rs,moves := ms} ap).2 := by
  have e := effects_private_perm f c hr hm
  simp only [Core.applyCommit,e,movement_perm c p.board p.limits hm]
  cases h : ap.follow <;> simp only [h,Id.run] <;> repeat first | rfl | split

theorem audience_perm (p : Core) (c : Config) (f : Frozen) (ap : Applied) (i : String)
    {rs : List Request} {ms : List Move} (hr : f.requests.Perm rs) (hm : f.moves.Perm ms) :
    ((p.applyCommit c f ap).2.filter (·.audience.contains i)) =
    ((p.applyCommit c {f with requests := rs,moves := ms} ap).2.filter (·.audience.contains i)) := by
  rw [commit_messages_perm p c f ap hr hm]

end Forward
