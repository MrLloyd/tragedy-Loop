import Model.Solitude

namespace Forward

theorem solitary_iff (m src : String) (b : List Living) (a : Living) (r : DeathRequest) :
    solitary m src b a = some r ↔
    neighbors b a = [r.victim] ∧ r.scope = m ∧ r.source = src ∧ r.holder = a.card := by
  cases r
  unfold solitary
  cases neighbors b a with
  | nil => simp
  | cons x xs =>
    cases xs <;> simp [eq_comm, and_comm, and_assoc, and_left_comm]

end Forward
