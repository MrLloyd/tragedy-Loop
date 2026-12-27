import Model.EventFlow

namespace Forward

theorem compatible_iff (ms : List Move) :
    compatible ms = true ↔ ∀ a ∈ ms, ∀ b ∈ ms, a.card = b.card → a.dest = b.dest := by
  simp only [compatible, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro h a ha b hb e
    exact (h a ha b hb).resolve_left (not_not_intro e)
  · intro h a ha b hb
    by_cases e : a.card = b.card
    · exact .inr (h a ha b hb e)
    · exact .inl e

theorem shared_compatible (a b : String) (xs ys : List String) (dest : String → String) :
    compatible (sharedMoves a b xs ys dest) = true ∧
    (sharedMoves a b xs ys dest).length = xs.length + ys.length := by
  constructor
  · apply (compatible_iff _).mpr
    intro x hx y hy eq
    have consistent (m : Move) (h : m ∈ sharedMoves a b xs ys dest) : m.dest = dest m.card := by
      rcases List.mem_append.mp h with hm|hm <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm <;> rfl
    rw [consistent x hx,consistent y hy,eq]
  · simp [sharedMoves]
end Forward


