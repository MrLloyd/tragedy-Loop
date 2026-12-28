import Space.Factors

/-! 有限地址族。describes 只描述值，不读取检索程序；exact 连接两者。 -/
namespace Joint

structure Seed where
  m : String
  talk : Nat
  loops : Nat
  days : Nat
  d : Option Nat
  calendar : List (Nat × String × String)
  board : List (String × String)
  deriving Repr, DecidableEq

abbrev AllowSlot := String → List String → String → String → Option String → Bool

structure Family (α : Type) where
  size : Nat
  get : Nat → Option α
  describes : α → Prop
  «exact» : ∀ a, describes a ↔ ∃ i, i < size ∧ get i = some a

namespace Family
variable {α β : Type}

def ofList (xs : List α) : Family α where
  size := xs.length
  get i := xs[i]?
  describes a := a ∈ xs
  «exact» a := by
    rw [List.mem_iff_getElem?]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨i,List.getElem?_eq_some_iff.mp h |>.choose,h⟩
    · rintro ⟨i,_,h⟩
      exact ⟨i,h⟩

def range (n : Nat) : Family Nat where
  size := n
  get i := if i < n then some i else none
  describes a := a < n
  «exact» a := by
    constructor
    · intro h
      exact ⟨a,h,if_pos h⟩
    · rintro ⟨i,h,e⟩
      simp only [if_pos h,Option.some.injEq] at e
      exact e ▸ h

def map (f : α → β) (s : Family α) : Family β where
  size := s.size
  get i := (s.get i).map f
  describes b := ∃ a, s.describes a ∧ f a = b
  «exact» b := by
    constructor
    · rintro ⟨a,h,rfl⟩
      obtain ⟨i,hi,he⟩ := (s.exact a).mp h
      exact ⟨i,hi,by simp [he]⟩
    · rintro ⟨i,hi,h⟩
      obtain ⟨a,e,rfl⟩ := Option.map_eq_some'.mp h
      exact ⟨a,(s.exact a).mpr ⟨i,hi,e⟩,rfl⟩

theorem encode {i j m n : Nat} (hi : i < m) (hj : j < n) :
    ∃ k, k < m*n ∧ k%m = i ∧ k/m = j := by
  have hm : 0 < m := by omega
  refine ⟨m*j+i,?_,?_,?_⟩
  · have h := Nat.mul_le_mul_left m hj
    rw [Nat.mul_succ] at h
    omega
  · rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  · rw [Nat.mul_add_div hm,Nat.div_eq_of_lt hi,Nat.add_zero]

/-- 较短的子域可留空地址。首层交错访问所有结构。 -/
def weave (s : Family α) (width : Nat) (f : α → Family β)
    (bound : ∀ a, s.describes a → (f a).size ≤ width) : Family β where
  size := s.size * width
  get k := do
    if k ≥ s.size * width then none else
      let a ← s.get (k % s.size)
      if k / s.size < (f a).size then (f a).get (k / s.size) else none
  describes b := ∃ a, s.describes a ∧ (f a).describes b
  «exact» b := by
    constructor
    · rintro ⟨a,ha,hb⟩
      obtain ⟨i,hi,e⟩ := (s.exact a).mp ha
      obtain ⟨j,hj,g⟩ := ((f a).exact b).mp hb
      obtain ⟨k,hk,hm,hd⟩ := encode hi (Nat.lt_of_lt_of_le hj (bound a ha))
      exact ⟨k,hk,by simp [Nat.not_le.mpr hk, hm, hd, e, hj, g]⟩
    · rintro ⟨k,hk,h⟩
      have hp : 0 < s.size := by
        by_cases hz : s.size = 0
        · simp [hz] at hk
        · omega
      simp only [if_neg (Nat.not_le.mpr hk), Bind.bind, Option.bind_eq_some] at h
      obtain ⟨a,ha,h⟩ := h
      split at h
      · rename_i hj
        exact ⟨a,(s.exact a).mpr ⟨_,Nat.mod_lt _ hp,ha⟩,((f a).exact b).mpr ⟨_,hj,h⟩⟩
      · contradiction

def prod (s : Family α) (t : Family β) : Family (α × β) :=
  weave s t.size (fun a => t.map (a, ·)) (fun _ _ => Nat.le_refl _)

def seq : List (Family α) → Family (List α)
  | [] => ofList [[]]
  | s::ss => (s.prod (seq ss)).map (fun p => p.1 :: p.2)

def maxWidth : List (Family α) → Nat
  | [] => 0
  | a::as => max a.size (maxWidth as)

theorem size_le_maxWidth {s : Family α} {ss : List (Family α)} (h : s ∈ ss) :
    s.size ≤ maxWidth ss := by
  induction ss with
  | nil => contradiction
  | cons a l ih =>
    rw [maxWidth]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def interleave (xs : List (Family α)) : Family α :=
  (ofList xs).weave (maxWidth xs) id fun _ h => size_le_maxWidth h

/-- 编址全部写法，重复元素也保留重数。 -/
theorem injections_perm [DecidableEq α] (n : Nat) (xs ys : List α) (h : xs.length = n) :
    ys ∈ Rule.Space.injections n xs ↔ ys.Perm xs := by
  induction n generalizing xs ys with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero h
    subst xs
    simp [Rule.Space.injections]
  | succ n ih =>
    rw [Rule.Space.injections,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,hys⟩
      obtain ⟨zs,hz,rfl⟩ := List.mem_map.mp hys
      exact List.cons_perm_iff_perm_erase.mpr ⟨ha,
        (ih _ _ (by rw [List.length_erase_of_mem ha,h]; rfl)).mp hz⟩
    · intro p
      cases ys with
      | nil => have := p.length_eq; simp [h] at this
      | cons a zs =>
        obtain ⟨ha,hz⟩ := List.cons_perm_iff_perm_erase.mp p
        exact ⟨a, ha, List.mem_map.mpr ⟨zs,
          (ih _ _ (by rw [List.length_erase_of_mem ha,h]; rfl)).mpr hz,rfl⟩⟩

def permutations [DecidableEq α] (xs : List α) : Family (List α) where
  size := Rule.Space.falling xs.length xs.length
  get := Rule.Space.injectionAt xs.length xs
  describes ys := ys.Perm xs
  «exact» ys := by
    simp only [Rule.Space.injectionAt_eq, ← Rule.Space.injections_length]
    exact (injections_perm _ xs ys rfl).symm.trans ((ofList _).exact ys)

end Family
end Joint
