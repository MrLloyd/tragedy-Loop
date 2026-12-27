import Finite.StockLimit

namespace Rule.Ledger
open Deal

def allowed (places : List V) (x : Count) :=
  x.1.2 ∈ kinds ∧ 0 < x.2 ∧
  (V.key "位置" x.1.1 ∈ places ∨ (x.1.1 ∈ boardNames ∧ x.1.2 = "密" ∧ x.2 ≤ 3))

structure Good (places : List V) (xs : List Count) : Prop where
  single : (xs.map Prod.fst).Nodup
  domain : ∀ x ∈ xs, allowed places x
  guard : weight xs ≤ 1

structure Requests (places : List V) (b : Pool) : Prop where
  additions : ∀ x ∈ b.plus, withinDomain places x.1
  available : GuardBudget b

theorem good_empty (places) : Good places [] := ⟨List.nodup_nil,by simp,Nat.zero_le _⟩

theorem projected_subset (b : Pool) (xs) :
    ((b.post xs).map Prod.fst).Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.refl []
  | cons q xs ih =>
    rw [Pool.post,List.flatMap_cons,Pool.atCell]
    split
    · exact ih.cons₂ _
    · exact ih.cons _

theorem positive_row {b : Pool} {xs x} (mem : x ∈ b.post xs) :
    x.1 ∈ xs ∧ 0 < x.2 ∧ x.2 = b.visible x.1 := by
  obtain ⟨q,h,y⟩ := List.mem_flatMap.mp mem
  unfold Pool.atCell at y
  split at y
  · cases List.mem_singleton.mp y
    exact ⟨h,by assumption,rfl⟩
  · contradiction

theorem to_domain {places x} (good : allowed places x) : withinDomain places x.1 :=
  ⟨good.1,good.2.2.imp_right And.left⟩

theorem cell_domain {b : Pool} {xs places}
    (prev : Good places b.old) (req : Requests places b) (support : Support b xs) :
    ∀ x ∈ b.post xs, allowed places x := by
  intro x h
  obtain ⟨member,positive,same⟩ := positive_row h
  obtain ⟨q,mem,eq⟩ := List.mem_map.mp ((support.same _).mp member)
  have key : withinDomain places x.1 := by
    rw [← eq]
    rcases List.mem_append.mp mem with a|a
    · exact to_domain (prev.domain _ a)
    · exact req.additions _ a
  refine ⟨key.1,positive,?_⟩
  rcases key.2 with actual|board
  · exact .inl actual
  rw [Pool.visible,if_pos board] at same
  right
  refine ⟨board,?_⟩
  split at same
  · exact ⟨by assumption,by omega⟩
  · omega

theorem posted_weight {xs : List Count} {q}
    (single : (xs.map Prod.fst).Nodup)
    (b : Pool) (exactRow : ∀ x ∈ xs, x.2 = b.visible x.1) :
    measure q xs ≤ b.visible q := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [head_measure]
    have h := List.nodup_cons.mp single
    split
    · rename_i eq
      rw [← eq,absent h.1,Nat.add_zero]
      exact Nat.le_of_eq (exactRow _ (List.mem_cons_self ..))
    · rw [Nat.zero_add]
      exact ih h.2 (fun y hy => exactRow _ (List.mem_cons_of_mem _ hy))

theorem post_good {b : Pool} {xs places}
    (prev : Good places b.old) (req : Requests places b) (support : Support b xs) :
    Good places (b.post xs) := by
  have one := support.unique.sublist (projected_subset b xs)
  refine ⟨one,cell_domain prev req support,?_⟩
  obtain ⟨p,permit⟩ := guard_budget prev.guard req.available
  apply permit_weight (p := p)
  exact fun z => Nat.le_trans (posted_weight one b (fun _ h => (positive_row h).2.2)) (permit z)

theorem balanced {lib s env v b places}
    (seen : Reads s b) (prev : Good places b.old) (req : Requests places b)
    (run : eval lib s env Stock.balances = .ok v) : ∃ xs, v = cells xs ∧ Good places xs := by
  obtain ⟨xs,held,eq⟩ := balance_exact seen lib env
  exact ⟨b.post xs,Except.ok.inj (run.symm.trans eq),post_good prev req held⟩

end Rule.Ledger
