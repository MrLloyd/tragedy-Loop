import Calculus.Syntax

namespace Rule.Space.Safety

/- 证书检验用的结构比较。逐个核对全部子项，证明相等后才允许合用语义。 -/
mutual
  def sameV : V → V → Bool
    | .n x, .n y => x == y
    | .b x, .b y => x == y
    | .key a x, .key b y => a == b && x == y
    | .pair a x, .pair b y => sameV a b && sameV x y
    | .many k t xs, .many m u ys => k == m && t == u && sameVs xs ys
    | .just x, .just y => sameV x y
    | .null t, .null u => t == u
    | _,_ => false
  def sameVs : List V → List V → Bool
    | [],[] => true
    | x::xs,y::ys => sameV x y && sameVs xs ys
    | _,_ => false
end

mutual
  theorem sameV_eq (x y : V) (h : sameV x y = true) : x = y := by
    cases x <;> cases y <;> try contradiction
    all_goals simp only [sameV,Bool.and_eq_true,beq_iff_eq] at h
    case pair => rw [sameV_eq _ _ h.1,sameV_eq _ _ h.2]
    case many => rw [h.1.1,h.1.2,sameVs_eq _ _ h.2]
    case just => exact congrArg V.just (sameV_eq _ _ h)
    all_goals simpa
  theorem sameVs_eq (xs ys : List V) (h : sameVs xs ys = true) : xs = ys := by
    cases xs <;> cases ys <;> try contradiction
    · rfl
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      rw [sameV_eq _ _ a,sameVs_eq _ _ b]
end

def sameE : E → E → Bool
  | .lit a, .lit b => sameV a b
  | .var a, .var b => a == b
  | .field v a, .field w b => v == w && a == b
  | .un f x, .un g y => f == g && sameE x y
  | .bin f a x, .bin g b y => f == g && sameE a b && sameE x y
  | .cond t a x, .cond u b y => sameE t u && sameE a b && sameE x y
  | .bind i a x, .bind j b y => i == j && sameE a b && sameE x y
  | .fold i n t a x, .fold j m u b y =>
    i == j && n == m && sameE t u && sameE a b && sameE x y
  | .call k x, .call l y => k == l && sameE x y
  | _,_ => false

theorem sameE_eq {x y} (h : sameE x y = true) : x = y := by
  induction x generalizing y <;> cases y <;> try contradiction
  all_goals simp only [sameE,Bool.and_eq_true,beq_iff_eq] at h
  · exact congrArg _ (sameV_eq _ _ h)
  · exact congrArg _ h
  · rw [h.1,h.2]
  · obtain ⟨a,b⟩ := h
    congr 1 <;> solve_by_elim
  · obtain ⟨⟨a,b⟩,c⟩ := h
    congr 1 <;> solve_by_elim
  · obtain ⟨⟨a,b⟩,c⟩ := h
    congr 1 <;> solve_by_elim
  · obtain ⟨⟨a,b⟩,c⟩ := h
    congr 1 <;> solve_by_elim
  · obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
    congr 1 <;> solve_by_elim
  · obtain ⟨a,b⟩ := h
    congr 1 <;> solve_by_elim

end Rule.Space.Safety
