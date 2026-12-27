import Finite.StockCertificate
import Rules.Invariant

/-! G3 收支的编码与 F8 实物表投影。 -/
namespace Rule.Ledger
open Invariant Deal Machine
set_option maxRecDepth 9000

def Ready (r : Row) := ∃ xs, r.lookup "tokens" = some (cells xs) ∧ Good (entityPlaces r) xs
def stepGuard (n : Nat) (entry : V) := match entry with
  | .pair (.pair _ (.key _ "护")) (.n k) => n + k
  | _ => n

theorem one_weight (n : Nat) (x : Count) :
    stepGuard n (row x) = n + if x.1.2 = "护" then x.2 else 0 := by
  rcases x with ⟨⟨a,k⟩,m⟩
  by_cases h : k = "护"
  · subst k; rfl
  delta stepGuard stepGuard.match_1
  dsimp only [row,code,V.casesOn]
  rw [dif_neg h,if_neg h,Nat.add_zero]

theorem weight_of (n : Nat) (xs : List Count) :
    (xs.map row).foldl stepGuard n = n + weight xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,one_weight,ih,weight,Nat.add_assoc]

theorem empty_ready {r : Row} (h : r.lookup "tokens" = some (cells [])) : Ready r :=
  ⟨[],h,good_empty _⟩

theorem encoded_row {x y} : row x = row y ↔ x = y := by
  simp only [row,V.pair.injEq,encoded,V.n.injEq]
  exact Prod.ext_iff.symm

theorem injective {xs ys} : cells xs = cells ys ↔ xs = ys := by
  simp only [cells,V.many.injEq,true_and]
  exact List.map_inj_right (fun _ _ h => encoded_row.mp h)

theorem Ready.stock {r} (h : Ready r) : Invariant.Stock r := by
  obtain ⟨xs,look,g⟩ := h
  have present : items r "tokens" = xs.map row := by rw [items,look];rfl
  constructor
  · rw [uniqueKeys,present,List.map_map]
    have valid : ((xs.map Prod.fst).map code).Nodup :=
      g.single.map code (fun _ _ ne e => ne (encoded.mp e))
    rw [List.map_map] at valid
    exact valid
  · intro entry mem
    rw [present] at mem
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
    have a := g.domain _ hit
    refine ⟨.key "位置" x.1.1,x.1.2,x.2,rfl,a.1,a.2.1,?_⟩
    exact a.2.2.imp_right (fun p => ⟨List.mem_map_of_mem p.1,p.2⟩)
  · rw [guards,present]
    change (xs.map row).foldl stepGuard 0 ≤ 1
    rw [weight_of,Nat.zero_add]
    exact g.guard

theorem Ready.with_old {r xs} (h : Ready r) (look : r.lookup "tokens" = some (cells xs)) :
    Good (entityPlaces r) xs := by
  obtain ⟨ys,e,g⟩ := h
  rw [e] at look
  rwa [← injective.mp (Option.some.inj look)]

theorem Ready.preserved {s u : Row} (h : Ready s) (eq : u.lookup "tokens" = s.lookup "tokens")
    (same : u.lookup "roster" = s.lookup "roster") : Ready u := by
  have equal : entityPlaces u = entityPlaces s := by
    simp only [entityPlaces,Invariant.entities,Invariant.names,items,same]
  rw [Ready,eq,equal]
  exact h

end Rule.Ledger
