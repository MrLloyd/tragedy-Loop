import Model.Config
namespace Forward

theorem validate_iff (c d : Config) (u : Option String) :
    validate c u = .ok d ↔ c.Valid ∧ u = none ∧ d = c := by
  unfold validate Config.Valid
  repeat' split
  all_goals simp_all
  · intro e
    simp_all
  · intro h₁ h₂
    omega
  · rw [eq_comm (a := c)]
    exact (and_iff_right (by omega : 0 < c.loops ∧ 0 < c.days)).symm

theorem exclusiveSwitch (c : Config) (h : c.Valid) :
    (c.m = "LL" → c.d = none ∧ c.talk = 0) ∧
    (c.m ≠ "LL" → ∃ d ≤ 1, c.d = some d) := by
  have sw := h.2.2.1
  unfold Config.switchOK at sw
  split at sw
  · simp_all
  · cases e : c.d <;> simp_all

end Forward

