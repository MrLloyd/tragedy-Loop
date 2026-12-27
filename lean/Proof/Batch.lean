import Model.Batch
namespace Forward

theorem bag_perm {rs ts : List Request} (h : rs.Perm ts) : bag rs = bag ts := by
  funext e
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [bag,List.map_cons,List.sum_cons] at *; rw [ih]
  | swap a b l => simp [bag,Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem commit_perm (c : Config) (b : Board) (lim : Limits) {rs ts : List Request} (h : rs.Perm ts) :
    commit c b lim rs = commit c b lim ts := by
  simp only [commit, bag_perm h]

theorem guard_bound (c : Config) (b : Board) (lim : Limits) (q : Bag) (a : String) :
    guardCost c b lim q a ≤ b.count a "护" ∧ guardCost c b lim q a ≤ hits c b lim q a := by
  unfold guardCost
  omega

theorem transfer_bound (available requested : Nat) :
    sent available requested ≤ available ∧ sent available requested ≤ requested := by
  unfold sent
  omega

theorem board_bound (k : Key) (v : Nat) (h : k.1 ∈ boards) :
    boundCell k v ≤ 3 ∧ (k.2 ≠ "密" → boundCell k v = 0) := by
  simp [boundCell,h]
  split <;> simp_all <;> omega

end Forward
