import Space.CostTrace

namespace Rule.Space.Safety

def Typed (v : V) (t : Ty) := v.ty = t ∧ v.valid = true

def Returns (r : Result V) (t : Ty) := ∃ v, r = .ok v ∧ Typed v t

def Elements (xs : List V) (t : Ty) := ∀ x ∈ xs, Typed x t

private def precedes (a b : V) := decide ((Lean.toJson a).compress ≤ (Lean.toJson b).compress)

private theorem sorted (xs : List V) :
    (xs.mergeSort precedes).Pairwise (fun x y => precedes x y = true) := by
  apply List.sorted_mergeSort
  · intro x y z
    simp only [precedes,decide_eq_true_eq]
    exact String.le_trans
  · intro x y
    simp only [precedes,Bool.or_eq_true,decide_eq_true_eq]
    exact String.le_total ..

private theorem uniq_sorted {xs : List V} {r : V → V → Prop}
    (h : xs.Pairwise r) : (uniq xs).Pairwise r := by
  induction xs with
  | nil => simp [uniq]
  | cons x xs ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp h
    apply List.pairwise_cons.mpr
    exact ⟨fun y hy => p y ((mem_uniq ..).mp (List.mem_filter.mp hy).1), (ih q).filter _⟩

private theorem uniq_clean {xs : List V} (h : xs.Nodup) : uniq xs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨ne,hn⟩ := List.nodup_cons.mp h
    rw [uniq,ih hn]
    congr 1
    exact List.filter_eq_self.mpr (fun x hx => by
      simp only [bne_iff_ne]
      intro e
      exact ne (e ▸ hx))

private theorem twice (k : Kind) (xs : List V) :
    arrange k precedes (arrange k precedes xs) = arrange k precedes xs := by
  cases k with
  | seq => rfl
  | bag => exact List.mergeSort_of_sorted (sorted xs)
  | set =>
    simp only [arrange,List.mergeSort_of_sorted (uniq_sorted (sorted xs))]
    exact uniq_clean (nodup_uniq _)

theorem many_iff {k t xs} :
    Typed (.many k t xs) (.many k t) ↔ xs = arrange k precedes xs ∧ Elements xs t := by
  rw [Typed,V.valid_many]
  simp only [V.ty,true_and,Bool.and_eq_true,beq_iff_eq,V.pack,V.many.injEq, and_self,
    List.all_eq_true,List.mem_attach,forall_const,Subtype.forall]
  rfl

theorem members {k t xs} (h : Typed (.many k t xs) (.many k t)) : Elements xs t :=
  (many_iff.mp h).2

theorem valid_seq {xs t} (h : Elements xs t) : Typed (.many .seq t xs) (.many .seq t) :=
  many_iff.mpr ⟨rfl,h⟩

theorem packed {k t xs} (h : Elements xs t) : Typed (.pack k t xs) (.many k t) := by
  refine many_iff.mpr ⟨(twice k xs).symm,?_⟩
  intro x hx
  apply h
  cases k <;> simpa [arrange] using hx

theorem singleton {x t} (k) (h : Typed x t) : Typed (.many k t [x]) (.many k t) := by
  apply many_iff.mpr
  constructor
  · cases k <;> simp [arrange,List.mergeSort,uniq]
  · intro v hv
    simp at hv
    exact hv.symm ▸ h

theorem just {v t} (h : Typed v t) : Typed (.just v) (.opt t) :=
  ⟨by rw [V.ty,h.1],by rw [V.valid,h.2]⟩

theorem pair {x y a b} (u : Typed x a) (v : Typed y b) : Typed (.pair x y) (.pair a b) :=
  ⟨by rw [V.ty,u.1,v.1],by rw [V.valid,u.2,v.2]; rfl⟩

theorem left {x y a b} (h : Typed (.pair x y) (.pair a b)) : Typed x a := by
  obtain ⟨e,g⟩ := h
  rw [V.ty] at e
  rw [V.valid] at g
  exact ⟨(Ty.pair.inj e).1,(Bool.and_eq_true_iff.mp g).1⟩

theorem right {x y a b} (h : Typed (.pair x y) (.pair a b)) : Typed y b := by
  obtain ⟨e,g⟩ := h
  rw [V.ty] at e
  rw [V.valid] at g
  exact ⟨(Ty.pair.inj e).2,(Bool.and_eq_true_iff.mp g).2⟩

end Rule.Space.Safety
