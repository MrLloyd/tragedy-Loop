import Lean.Data.Json
open Lean

namespace Rule

inductive Kind where
  | seq | set | bag
  deriving DecidableEq, Repr, ToJson, FromJson, Inhabited

inductive Ty where
  | nat | bit | key (sort : String)
  | pair (a b : Ty)
  | many (kind : Kind) (elem : Ty)
  | opt (t : Ty)
  deriving DecidableEq, Repr, ToJson, FromJson, Inhabited

inductive V where
  | n (v : Nat)
  | b (v : Bool)
  | key (sort value : String)
  | pair (x y : V)
  | many (kind : Kind) (elem : Ty) (xs : List V)
  | null (t : Ty)
  | just (x : V)
  deriving Repr, ToJson, FromJson, Inhabited

mutual
  def V.dec (x y : V) : Decidable (x = y) := by
    cases x <;> cases y <;> try (apply isFalse; intro h; solve | cases h)
    all_goals simp only [V.n.injEq, V.b.injEq, V.key.injEq, V.pair.injEq, V.many.injEq, V.null.injEq, V.just.injEq]
    all_goals first
      | exact inferInstance
      | exact @instDecidableAnd _ _ (V.dec _ _) (V.dec _ _)
      | exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (V.decs _ _))
      | exact V.dec _ _
  def V.decs (xs ys : List V) : Decidable (xs = ys) := by
    cases xs <;> cases ys <;> try (apply isFalse; intro h; solve | cases h)
    · exact isTrue rfl
    simp only [List.cons.injEq]
    exact @instDecidableAnd _ _ (V.dec _ _) (V.decs _ _)
end

instance : DecidableEq V := V.dec

abbrev Row := List (String × V)
abbrev Layout := List (String × Ty)
end Rule
