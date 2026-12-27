import Space.Factors
namespace Rule.Space

variable {α : Type}

/-- 每列独立，右列变化最快。零列有且仅有空元组，含空列时域为空。 -/
def product : List (List α) → List (List α)
  | [] => [[]]
  | xs::xss =>
    let rest := product xss
    xs.flatMap (fun x => rest.map (x::·))

def productSize : List (List α) → Nat
  | [] => 1
  | xs::xss => xs.length * productSize xss

theorem product_length (xss : List (List α)) : (product xss).length = productSize xss := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [product,productSize]
    apply uniform_length
    intro _ _
    simp [ih]

def productAt : List (List α) → Nat → Option (List α)
  | [], i => [[]][i]?
  | xs::xss, i =>
    let k := productSize xss
    xs[i/k]?.bind fun x => (productAt xss (i%k)).map (x::·)

theorem productAt_eq (xss : List (List α)) (i : Nat) :
    productAt xss i = (product xss)[i]? := by
  induction xss generalizing i with
  | nil => rfl
  | cons xs xss ih =>
    simp only [product]
    rw [uniform_index _ _ (productSize xss) _ i]
    · simp only [productAt,ih,List.getElem?_map]
    · intro _ _
      simp [product_length]

def fits [DecidableEq α] : List (List α) → List α → Bool
  | [], [] => true
  | xs::xss, v::vs => xs.contains v && fits xss vs
  | _,_ => false

theorem fits_iff [DecidableEq α] (xss : List (List α)) (v : List α) :
    fits xss v ↔ v ∈ product xss := by
  induction xss generalizing v with
  | nil => cases v <;> simp [fits,product]
  | cons xs xss ih => cases v <;> simp [fits,product,ih]

theorem product_size_power (n : Nat) (xs : List α) :
    productSize (List.replicate n xs) = xs.length ^ n := by
  induction n with
  | zero => simp [productSize]
  | succ n ih =>
    rw [List.replicate_succ,productSize,ih,Nat.pow_succ,Nat.mul_comm]

theorem power_iff (n : Nat) (xs v : List α) :
    v ∈ product (List.replicate n xs) ↔ v.length = n ∧ v ⊆ xs := by
  induction n generalizing v with
  | zero => cases v <;> simp [product]
  | succ n ih =>
    cases v with
    | nil => simp [List.replicate_succ,product]
    | cons x v =>
      simp [List.replicate_succ,product,ih,List.cons_subset,and_assoc,and_left_comm,and_comm]

def wordAt (xs : List α) : Nat → Nat → Option (List α)
  | 0, i => [[]][i]?
  | n+1, i =>
    let k := xs.length ^ n
    xs[i/k]?.bind fun x => (wordAt xs n (i%k)).map (x::·)

theorem wordAt_eq (xs : List α) (n i : Nat) :
    wordAt xs n i = (product (List.replicate n xs))[i]? := by
  rw [← productAt_eq]
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [wordAt,List.replicate_succ,productAt,product_size_power,ih]

/-- 判断拼接值时检查所有切分，防止误收前缀相同的变长元组。 -/
theorem append_iff (xs ys : List (List α)) (v : List α) :
    v ∈ (xs.flatMap fun x => ys.map (x ++ ·)) ↔
    ∃ i, i < v.length + 1 ∧ v.take i ∈ xs ∧ v.drop i ∈ ys := by
  constructor
  · intro h
    obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    exact ⟨x.length,by simp; omega,by simpa using hx,by simpa using hy⟩
  · rintro ⟨i,_,hx,hy⟩
    exact List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,hy,List.take_append_drop i v⟩⟩

end Rule.Space
