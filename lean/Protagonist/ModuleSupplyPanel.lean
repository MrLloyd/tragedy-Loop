import Protagonist.ModuleSupplyGrid

/-! 逐次更新完整的实物、附着地址。每个地址最多一笔，撤下后无残数。
    数量为零时删除该笔，以便后续按格计种类或求和。 -/
namespace Joint.ModuleSupport.Delta
open Joint.Plot
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

section
variable {α : Type} [BEq α] [LawfulBEq α]

def patchCount (xs : List (α × Nat)) (a : α) (n : Nat) :=
  let rest := xs.filter (·.1 != a)
  if n == 0 then rest else (a,n)::rest

theorem count_here (xs : List (α × Nat)) (a : α) (n : Nat) :
    ((patchCount xs a n).lookup a).getD 0 = n := by
  have gone : (xs.filter (·.1 != a)).lookup a = none := by
    refine List.lookup_eq_none_iff.mpr (fun p m => ?_)
    rw [bne_iff_ne]
    exact Ne.symm (bne_iff_ne.mp (List.mem_filter.mp m).2)
  unfold patchCount
  by_cases zero : n = 0
  · simp [zero,gone]
  · simp [zero,List.lookup_cons]

theorem count_else (xs : List (α × Nat)) {a b : α} (ne : a ≠ b) (n : Nat) :
    (patchCount xs b n).lookup a = xs.lookup a := by
  have same : (xs.filter (·.1 != b)).lookup a = xs.lookup a := by
    induction xs with
    | nil => rfl
    | cons x tail ih =>
      obtain ⟨k,v⟩ := x
      by_cases eq : k = b
      · subst k
        simp [List.lookup_cons,show (a == b) = false by simp [ne],ih]
      · simp [List.lookup_cons,eq,ih]
  unfold patchCount
  dsimp only
  split <;> simp only [List.lookup_cons,show (a == b) = false by simp [ne],same]

structure PositiveCells (xs : List (α × Nat)) : Prop where
  single : (xs.map Prod.fst).Nodup
  positive : ∀ x ∈ xs, 0 < x.2

theorem PositiveCells.keep {xs : List (α × Nat)} (ok : PositiveCells xs) (a : α) (n : Nat) :
    PositiveCells (patchCount xs a n) := by
  let rest := xs.filter (·.1 != a)
  have remains : PositiveCells rest := by
    refine ⟨((List.filter_sublist).map _).nodup ok.single,?_⟩
    exact fun x mem => ok.positive x (List.mem_filter.mp mem).1
  have no : a ∉ rest.map Prod.fst := by
    intro m
    obtain ⟨x,h,eq⟩ := List.mem_map.mp m
    exact (bne_iff_ne.mp (List.mem_filter.mp h).2) eq
  unfold patchCount
  dsimp only
  split
  · exact remains
  · rename_i more
    refine ⟨List.nodup_cons.mpr ⟨no,remains.single⟩,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl|inside
    · exact Nat.pos_of_ne_zero (fun eq => more (beq_iff_eq.mpr eq))
    · exact remains.positive _ inside

theorem PositiveCells.lookup {xs : List (α × Nat)} (ok : PositiveCells xs) (a : α) (n : Nat) :
    (a,n) ∈ xs ↔ 0 < n ∧ (xs.lookup a).getD 0 = n := by
  induction xs with
  | nil => simp;omega
  | cons x xs ih =>
    obtain ⟨k,b⟩ := x
    obtain ⟨no,tail⟩ := List.nodup_cons.mp ok.single
    have smaller : PositiveCells xs :=
      ⟨tail,fun y m => ok.positive y (List.mem_cons_of_mem _ m)⟩
    have pos : 0 < b := ok.positive _ List.mem_cons_self
    by_cases eq : a = k
    · subst k
      have none : (a,n) ∉ xs := fun m => no (List.mem_map.mpr ⟨_,m,rfl⟩)
      simp [List.lookup_cons,none]
      exact ⟨fun h => ⟨h ▸ pos,h.symm⟩,fun h => h.2.symm⟩
    · simp [List.lookup_cons,show (a == k) = false by simp [eq],eq,ih smaller]

end

def Positive (p : Panel) := PositiveCells p.counters ∧ PositiveCells p.attached

theorem Positive.write {p} (h : Positive p) (r : Coord) : Positive (p.write r) := by
  refine cases_panel p r (fun _ q => Positive q) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros; first | exact h | skip
  · rename_i a xs
    have eq : (p.write ("角色"::a::"="::xs)).counters = p.counters ∧
        (p.write ("角色"::a::"="::xs)).attached = p.attached := by
      change (let rem := p.places.filter (·.1 != a)
              let dead := p.dead.erase a
              let next := match xs with
                | [z,v] => {p with places := (a,z)::rem,dead := if v == "死" then a::dead else dead}
                | _ => {p with places := rem,dead := dead}
              next.counters = p.counters ∧ next.attached = p.attached)
      dsimp only;split <;> exact ⟨rfl,rfl⟩
    rw [Positive,eq.1,eq.2]
    exact h
  · exact ⟨h.1,h.2.keep _ _⟩
  · exact ⟨h.1.keep _ _,h.2⟩

theorem Positive.all {p} (h : Positive p) (rs : List Coord) :
    Positive (rs.foldl Panel.write p) := by
  induction rs generalizing p with
  | nil => exact h
  | cons r rs ih => exact ih (h.write r)


theorem card_effect (p : Panel) (a : String) (args : Coord) :
    p.write ("角色"::a::"="::args) =
      (let rem := p.places.filter (·.1 != a)
       let dead := p.dead.erase a
       match args with
       | [z,v] => {p with places := (a,z)::rem,dead := if v == "死" then a::dead else dead}
       | _ => {p with places := rem,dead := dead}) := rfl

theorem aside_meter (p : Panel) (r : Coord) (other : r.take 1 ≠ ["槽"]) :
    (p.write r).meter = p.meter := by
  refine cases_panel p r (fun row t => row.take 1 ≠ ["槽"] → t.meter = p.meter)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ other
  all_goals intros;intro away;first | rfl | skip
  · exact False.elim (away rfl)
  · rw [card_effect]; dsimp only; split <;> rfl

theorem aside_counter (a k : String) (p : Panel) (r : Coord)
    (other : r.take 3 ≠ ["实物",a,k]) : (p.write r).count a k = p.count a k := by
  refine cases_panel p r (fun row t => row.take 3 ≠ ["实物",a,k] → t.count a k = p.count a k)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ other
  all_goals intros;intro away;first | rfl | skip
  · rw [card_effect]; dsimp only; split <;> rfl
  · rename_i x y z
    have ne : (a,k) ≠ (x,y) := by intro eq;cases eq; exact away rfl
    exact congrArg (fun v => Option.getD v 0) (count_else p.counters ne (z.toNat?.getD 0))

theorem aside_attached (a : String) (p : Panel) (r : Coord)
    (other : r.take 2 ≠ ["附着",a]) : (p.write r).attached.lookup a = p.attached.lookup a := by
  refine cases_panel p r (fun row t =>
    row.take 2 ≠ ["附着",a] → t.attached.lookup a = p.attached.lookup a)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ other
  all_goals intros;intro away;first | rfl | skip
  · rw [card_effect]; dsimp only; split <;> rfl
  · rename_i x y
    have ne : a ≠ x := by intro eq;cases eq; exact away rfl
    exact count_else p.attached ne (y.toNat?.getD 0)

end Joint.ModuleSupport.Delta
