import Calculus.Access
namespace Rule
variable {α β : Type} [DecidableEq α] (le : α → α → Bool)

theorem sequence_order (xs ys : List α) :
    arrange .seq le (xs ++ ys) = xs ++ ys := rfl

theorem bag_card (xs ys : List α) :
    (arrange .bag le (xs ++ ys)).length = xs.length + ys.length :=
  (List.mergeSort_perm _ le).length_eq.trans List.length_append

theorem bag_count (xs ys : List α) (a : α) :
    (arrange .bag le (xs ++ ys)).count a = xs.count a + ys.count a :=
  ((List.mergeSort_perm _ le).count_eq a).trans List.count_append

theorem set_count' (xs : List α) (h : xs.Nodup) (a : α) :
    xs.count a = if a ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp h
    by_cases ha : x = a
    · subst x; simp [List.count_cons,ih hn,hx]
    · simp [List.count_cons,ih hn,ha, Ne.symm ha]

theorem set_count (xs : List α) (a : α) :
    (arrange .set le xs).count a = if a ∈ xs then 1 else 0 := by
  unfold arrange
  rw [set_count' _ (Space.nodup_uniq (xs.mergeSort le)) a]
  simp [arrange]

theorem set_card (xs ys : List α) (same : ∀ a, a ∈ xs ↔ a ∈ ys) :
    (arrange .set le xs).Perm (arrange .set le ys) ∧
    (arrange .set le xs).length = (arrange .set le ys).length := by
  have h : (arrange .set le xs).Perm (arrange .set le ys) :=
    List.perm_iff_count.mpr (fun a => by simp only [set_count, same])
  exact ⟨h,h.length_eq⟩

theorem bag_perm (xs ys : List α) (h : xs.Perm ys) :
    (arrange .bag le xs).Perm (arrange .bag le ys) :=
  (List.mergeSort_perm xs le).trans (h.trans (List.mergeSort_perm ys le).symm)

theorem fold_perm (xs ys : List α) (h : xs.Perm ys) (init : β) (f : β → α → β)
    (comm : ∀ a b z, f (f z a) b = f (f z b) a) :
    (arrange .bag le xs).foldl f init = (arrange .bag le ys).foldl f init :=
  (bag_perm le xs ys h).foldl_eq' (fun a _ b _ => comm a b) init
end Rule
