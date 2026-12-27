import Model.State
import Proof.Config
namespace Forward

theorem initial_safe (c : Config) (h : c.Valid) : Inv (initial c) := by
  have hl := h.2.2.2.1.1
  simp [Inv, initial, h, Board.safe, Core.keys, Board.keys, Core.control, Core.references, clearBoard, outcome, hl]
  split <;> simp_all <;> omega

theorem initialize_iff (c : Config) (s : State) :
    initializeGame c = .ok s ↔ c.Valid ∧ s = initial c := by
  unfold initializeGame
  cases h : validate c with
  | error e =>
    have hn : ¬c.Valid := fun v => by
      have eq := (validate_iff c c none).mpr ⟨v,rfl,rfl⟩
      rw [h] at eq
      contradiction
    simp [Except.map, hn]
  | ok d =>
    obtain ⟨v,_,rfl⟩ := (validate_iff c d none).mp h
    simp [Except.map, v,eq_comm]

theorem initial_unique (c : Config) (h : c.Valid) :
    ∃ s, initializeGame c = .ok s ∧ Inv s ∧ ∀ t, initializeGame c = .ok t → t = s :=
  ⟨initial c, (initialize_iff _ _).mpr ⟨h,rfl⟩, initial_safe c h,
   fun t ht => ((initialize_iff _ t).mp ht).2⟩

theorem first_private (c : Config) (i : String) (hi : i ≠ "J") :
    (firstView c i).secret = none ∧ (firstView c i).d = c.d := by
  simp [firstView,hi]
end Forward

