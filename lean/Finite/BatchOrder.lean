import Finite.EventEval

/-! 同批来源的计算次序可以置换。参数位置跟随来源，不跟随调度次序。
    先在同一冻结快照上对每一来源生成参数，之后才合成有序标签和写入。 -/
namespace Rule.SameBatch
open Casting Death

abbrev Order (n : Nat) := { is : List Nat // is.Perm (List.range n) }
def straight (n : Nat) : Order n := ⟨List.range n,.refl _⟩
def reversed (n : Nat) : Order n := ⟨(List.range n).reverse,List.reverse_perm _⟩
def generated (order : List Nat) (f : Nat → α) := order.map fun i => (i,f i)
def gathered {n : Nat} (order : Order n) (f : Nat → α) :=
  let computed := generated order.val f
  (List.range n).filterMap fun i => computed.lookup i

theorem computed_origin {order : List Nat} {i : Nat} (f : Nat → α) (h : i ∈ order) :
    (generated order f).lookup i = some (f i) := by
  induction order with
  | nil => contradiction
  | cons a xs ih =>
    simp only [generated,List.map_cons,List.lookup_cons] at *
    by_cases e : i = a
    · subst a; simp
    · simp [show (i == a) = false by simp [e],ih ((List.mem_cons.mp h).resolve_left e)]

theorem gather_map {n : Nat} (order : Order n) (f : Nat → α) :
    gathered order f = (List.range n).map f := by
  have aux : ∀ xs : List Nat, xs ⊆ order.val →
      xs.filterMap (fun i => (generated order.val f).lookup i) = xs.map f := by
    intro xs
    induction xs with
    | nil => exact fun _ => rfl
    | cons a xs ih =>
      intro sub
      rw [List.filterMap_cons,computed_origin f (sub (List.mem_cons_self ..)),
        ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
      rfl
  exact aux _ (fun _ h => order.property.mem_iff.mpr h)

theorem reorder {n : Nat} (p q : Order n) (f : Nat → α) : gathered p f = gathered q f := by
  rw [gather_map,gather_map]

def jobs (f : α → β) (xs : List α) (order : Order xs.length) : List β :=
  (gathered order (fun i => xs[i]?.map f)).filterMap id

theorem jobs_exact (f : α → β) (xs : List α) (order : Order xs.length) :
    jobs f xs order = xs.map f := by
  let atPos := fun (i : Nat) => xs[i]?.map f
  have eq : (List.range xs.length).map atPos = (xs.map f).map some := by
    apply List.ext_getElem
    · simp
    intro i ok _
    have hi : i < xs.length := by simpa using ok
    simp [atPos,List.getElem?_eq_getElem hi]
  unfold jobs
  rw [gather_map,eq]
  simp [List.filterMap_map,Function.comp_def]

theorem preserving {p q : List Nat} {n : Nat} (perm : p.Perm q)
    (pOk : p.Perm (List.range n)) (f : Nat → α) :
    (generated p f).Perm (generated q f) ∧
    (generated q f).length = n ∧ ((generated q f).map Prod.fst).Nodup := by
  have valid := perm.symm.trans pOk
  refine ⟨perm.map _,?_,?_⟩
  · simpa [generated] using valid.length_eq
  · simpa [generated,List.map_map,Function.comp_def] using valid.nodup_iff.mpr List.nodup_range

end Rule.SameBatch
