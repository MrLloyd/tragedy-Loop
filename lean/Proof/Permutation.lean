import Proof.Simultaneous
import Proof.Transition
namespace Forward
section
local instance : Std.Irrefl (fun a b : String => a < b) := ⟨String.lt_irrefl⟩
local instance : Std.Asymm (fun a b : String => a < b) := ⟨fun _ _ => String.lt_asymm⟩
local instance : Std.Antisymm (fun a b : String => ¬a < b) :=
  ⟨fun _ _ ab ba => String.le_antisymm (String.not_lt.mp ba) (String.not_lt.mp ab)⟩
local instance : Std.Total (fun a b : String => ¬a < b) :=
  ⟨fun a b => by simp only [String.not_lt]; exact String.le_total b a⟩
local instance : Trans (fun a b : String => ¬a < b) (fun a b : String => ¬a < b)
    (fun a b : String => ¬a < b) :=
  ⟨fun ab bc => String.not_lt.mpr (String.le_trans (String.not_lt.mp bc) (String.not_lt.mp ab))⟩

private theorem move_unique (xs ys : List Move) (h : xs.Perm ys)
    (hx : xs.Pairwise (fun a b => a.key ≤ b.key)) (hy : ys.Pairwise (fun a b => a.key ≤ b.key)) :
    xs = ys := by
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
        have he := List.le_antisymm (a y ((List.mem_cons.mp hyx).resolve_left (Ne.symm e)))
             (c x ((List.mem_cons.mp hxy).resolve_left e))
        cases x; cases y
        simp [Move.key] at he
        exact False.elim (e (by simp [he]))

private theorem key_unique (xs ys : List (List String)) (h : xs.Perm ys)
    (hx : xs.Pairwise (fun a b => a ≤ b)) (hy : ys.Pairwise (fun a b => a ≤ b)) :
    xs = ys := by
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
        have he := List.le_antisymm (a y ((List.mem_cons.mp hyx).resolve_left (Ne.symm e)))
             (c x ((List.mem_cons.mp hxy).resolve_left e))
        exact False.elim (e he)

theorem panel_delta_perm {a b x y : Panel} (ha : a.Perm x) (hb : b.Perm y)
    (hx : ∀ k, a.lookup k = x.lookup k) (hy : ∀ k, b.lookup k = y.lookup k) :
    panelDelta a b = panelDelta x y := by
  let cmp := fun a b : List String => decide (a ≤ b)
  have sorted (xs : List (List String)) :
      (xs.mergeSort cmp).Pairwise (· ≤ ·) := by
    have h := List.sorted_mergeSort (le := cmp)
      (by simp [cmp]; exact fun _ _ _ => List.le_trans)
      (by simp [cmp]; exact List.le_total) xs
    simpa [cmp] using h
  have h := (ha.map Prod.fst).append (hb.map Prod.fst)
  have eq := key_unique _ _ ((List.mergeSort_perm _ cmp).trans
    (h.trans (List.mergeSort_perm _ cmp).symm)) (sorted _) (sorted _)
  unfold cmp at eq
  simp only [panelDelta,eq,hx,hy]

theorem move_actual_perm (m : Movement) (b : Board) {ms ns : List Move}
    (h : ms.Perm ns) : m.actual b ms = m.actual b ns := by
  let cmp := fun a b : Move => decide (a.key ≤ b.key)
  have sorted (xs : List Move) :
      (xs.mergeSort cmp).Pairwise (fun a b => a.key ≤ b.key) := by
    have a := List.sorted_mergeSort (le := cmp)
      (by simp [cmp]; exact fun _ _ _ => List.le_trans)
      (by simp [cmp]; exact fun _ _ => List.le_total _ _) xs
    simpa [cmp] using a
  have eq := move_unique _ _ ((List.mergeSort_perm ms cmp).trans
    (h.trans (List.mergeSort_perm ns cmp).symm)) (sorted _) (sorted _)
  unfold Movement.actual
  unfold cmp at eq
  rw [eq]
end

theorem applied_perm (c : Config) (b : Board) (lim : Limits) (used : List Nat)
    (f : Frozen) {rs : List Request} {ms : List Move} (hr : f.requests.Perm rs) (hm : f.moves.Perm ms) :
    Frame.execute c b lim used (.submit f) =
      Frame.execute c b lim used (.submit {f with requests := rs,moves := ms}) := by
  simp only [Frame.execute,commit_perm c b lim hr,movement_perm c b lim hm,move_actual_perm _ _ hm]

theorem triggered_perm (p : Core) (c : Config) (f : Frozen) (ap : Applied)
    {rs : List Request} {ms : List Move} (hr : f.requests.Perm rs) (hm : f.moves.Perm ms) :
    p.applyCommit c f ap = p.applyCommit c {f with requests := rs,moves := ms} ap := by
  simp only [Core.applyCommit,Frame.after,effects_private_perm f c hr hm,movement_perm c p.board p.limits hm]

theorem submit_instruction_perm (p : Core) (s : State) (f : Frozen)
    {rs : List Request} {ms : List Move} (hr : f.requests.Perm rs) (hm : f.moves.Perm ms) :
    frames s.config p (.submit f) (immediate s) =
    frames s.config p (.submit {f with requests := rs,moves := ms}) (immediate s) := by
  simp only [frames,applied_perm _ _ _ _ f hr hm,triggered_perm p s.config f _ hr hm]

theorem submit_observe_perm (p : Core) (s : State) (f : Frozen) (seat : String) (l : Label)
    {rs : List Request} {ms : List Move} (hr : f.requests.Perm rs) (hm : f.moves.Perm ms) :
    let view := fun (j : Live) =>
      let i := j.instruction
      (i.labels,(i.apply? l).map (fun d => (d.1,project seat d.2)))
    (frames s.config p (.submit f) (immediate s)).map view =
    (frames s.config p (.submit {f with requests := rs,moves := ms}) (immediate s)).map view := by
  rw [submit_instruction_perm p s f hr hm]

end Forward
