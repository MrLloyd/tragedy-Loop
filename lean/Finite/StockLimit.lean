import Finite.StockBalance

/-! 单枚护卫的全局资源。证明扣减、新放和转移三种来源均保持上界。
    上界施加于来源，求值器无需选择某个接收人来处理超额请求。 -/
namespace Rule.Ledger
open Deal

def kinds := ["友","不安","密","护","希","绝"]
def withinDomain (places : List V) (a : Cell) : Prop :=
  a.2 ∈ kinds ∧ (V.key "位置" a.1 ∈ places ∨ a.1 ∈ boardNames)
def guardAt (z : String) : Cell := (z,"护")
def permits (p : String) (xs : List Count) :=
  ∀ z, measure (guardAt z) xs ≤ if z = p then 1 else 0
def noGuards (xs : List Count) := ∀ z, measure (guardAt z) xs = 0
def weight : List Count → Nat
  | [] => 0
  | x::xs => (if x.1.2 = "护" then x.2 else 0) + weight xs

theorem head_measure (a : Cell) (x : Count) (xs : List Count) :
    measure a (x::xs) = (if x.1 = a then x.2 else 0) + measure a xs := by
  simp only [measure,List.map_cons,List.sum_cons]

theorem guard_le (xs : List Count) (z) : measure (guardAt z) xs ≤ weight xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [head_measure,weight]
    by_cases same : x.1 = guardAt z
    · rw [if_pos same,same]
      exact Nat.add_le_add_left ih _
    · rw [if_neg same]
      exact Nat.add_le_add (Nat.zero_le _) ih

theorem weight_zero {xs} (hx : weight xs = 0) : noGuards xs :=
  fun z => Nat.eq_zero_of_le_zero (Nat.le_trans (guard_le xs z) (Nat.le_of_eq hx))

theorem weight_one {xs} (hx : weight xs ≤ 1) : ∃ p, permits p xs := by
  induction xs with
  | nil => exact ⟨"",fun _ => Nat.zero_le _⟩
  | cons x xs ih =>
    rw [weight] at hx
    have tail : weight xs ≤ 1 := by omega
    obtain ⟨p,perm⟩ := ih tail
    by_cases here : x.1.2 = "护" ∧ 0 < x.2
    · rw [if_pos here.1] at hx
      have zero := weight_zero (xs:=xs) (by omega)
      refine ⟨x.1.1,fun z => ?_⟩
      rw [head_measure,zero,Nat.add_zero]
      split
      · rename_i e
        have same : x.1.1 = z := congrArg Prod.fst e
        rw [if_pos same.symm]
        omega
      · exact Nat.zero_le _
    · refine ⟨p,fun z => ?_⟩
      rw [head_measure]
      have empty : (if x.1 = guardAt z then x.2 else 0) = 0 := by
        split
        · rename_i e
          have h : x.1.2 = "护" := congrArg Prod.snd e
          exact Nat.eq_zero_of_not_pos (fun k => here ⟨h,k⟩)
        · rfl
      rw [empty,Nat.zero_add]; exact perm z

theorem zero_weight {xs} (h : noGuards xs) : weight xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail : noGuards xs := by
      intro z
      have e := h z
      rw [head_measure] at e
      omega
    rw [weight,ih tail,Nat.add_zero]
    split
    · rename_i ok
      have same : x.1 = guardAt x.1.1 := Prod.ext rfl ok
      have e := h x.1.1
      rw [head_measure,if_pos same] at e
      omega
    · rfl

theorem permit_weight {xs p} (h : permits p xs) : weight xs ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have tail : permits p xs := by
      intro z
      have e := h z
      rw [head_measure] at e
      omega
    rw [weight]
    split
    · rename_i ok
      by_cases pos : 0 < x.2
      · have same : x.1 = guardAt x.1.1 := Prod.ext rfl ok
        have e := h x.1.1
        rw [head_measure,if_pos same] at e
        have active : x.1.1 = p := by split at e <;> first | assumption | omega
        have zero : noGuards xs := by
          intro z
          have y := tail z
          by_cases eq : z = p
          · rw [← active] at eq
            rw [eq];split at e <;> omega
          · rw [if_neg eq] at y;omega
        rw [zero_weight zero]
        split at e <;> omega
      · have := ih tail; omega
    · rw [Nat.zero_add]; exact ih tail

/-- 未动护卫或只消耗、新护时原盘为空、转移时原盘唯一一枚被本批扣去。 -/
def GuardBudget (b : Pool) :=
  noGuards b.plus ∨ ((∃ p, permits p b.plus) ∧
    (noGuards b.old ∨ ∃ z, 0 < measure (guardAt z) b.old ∧ 0 < measure (guardAt z) b.minus))

theorem guard_budget {b : Pool} (prev : weight b.old ≤ 1) (h : GuardBudget b) :
    ∃ p, ∀ z, b.visible (guardAt z) ≤ if z = p then 1 else 0 := by
  obtain ⟨q,old⟩ := weight_one prev
  have upper (z) : b.visible (guardAt z) ≤ net (guardAt z) b.old b.minus b.plus := by
    unfold Pool.visible Pool.proposed
    split
    · rw [if_neg (show (guardAt z).2 ≠ "密" from (by decide : "护" ≠ "密"))]; exact Nat.zero_le _
    · exact Nat.le_refl _
  rcases h with free|⟨⟨p,credit⟩,consumed⟩
  · refine ⟨q,fun z => Nat.le_trans (upper z) ?_⟩
    rw [net,free,Nat.add_zero]
    exact Nat.le_trans (Nat.sub_le ..) (old z)
  · refine ⟨p,fun z => Nat.le_trans (upper z) ?_⟩
    have none : measure (guardAt z) b.old ≤ measure (guardAt z) b.minus := by
      rcases consumed with free | ⟨a,there,debit⟩
      · rw [free]; exact Nat.zero_le _
      have w := old a
      have x := old z
      have e : a = q := by split at w <;> first | assumption | omega
      subst a
      by_cases k : z = q
      · subst z;split at w <;> omega
      · rw [if_neg k] at x;omega
    rw [net,Nat.sub_eq_zero_of_le none,Nat.zero_add]
    exact credit z

end Rule.Ledger
