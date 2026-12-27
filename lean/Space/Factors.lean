import Std

/-! 有限域的索引。数学展开与按编号访问分别定义，避免用展开证明自身。 -/
namespace Rule.Space

variable {α β : Type}

theorem uniform_length (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,h a (by simp),
      ih (fun x hx => h x (by simp [hx])),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem uniform_index (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length = k) (i : Nat) :
    (xs.flatMap f)[i]? = xs[i / k]?.bind (fun x => (f x)[i % k]?) := by
  by_cases hk : k = 0
  · rw [List.getElem?_eq_none (by simp [uniform_length xs f k h, hk])]
    cases e : xs[i / k]? with
    | none => rfl
    | some a =>
      have ha := h a (List.mem_iff_getElem?.mpr ⟨_,e⟩)
      exact (List.getElem?_eq_none (by simp [ha,hk])).symm
  induction xs generalizing i with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    rw [List.flatMap_cons]
    by_cases hi : i < k
    · rw [List.getElem?_append_left (by simpa [ha]),Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]
      rfl
    · have ge := Nat.le_of_not_gt hi
      rw [List.getElem?_append_right (by simpa [ha]),ha,
          ih (fun x hx => h x (by simp [hx])),Nat.div_eq_sub_div (by omega) ge,
          Nat.mod_eq_sub_mod ge,List.getElem?_cons_succ]

/-- 按第一次出现的次序去重。 -/
def uniq [DecidableEq α] : List α → List α
  | [] => []
  | a::xs => a :: (uniq xs).filter (· != a)

@[simp] theorem mem_uniq [DecidableEq α] (x : α) (xs : List α) :
    x ∈ uniq xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniq]
  | cons a xs ih =>
    by_cases h : x = a <;> simp [uniq,ih,h]

theorem nodup_uniq [DecidableEq α] (xs : List α) : (uniq xs).Nodup := by
  induction xs with
  | nil => simp [uniq]
  | cons a xs ih =>
    rw [uniq,List.nodup_cons]
    exact ⟨by simp,ih.filter _⟩

theorem uniq_eq [DecidableEq α] {xs : List α} (h : xs.Nodup) : uniq xs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.nodup_cons] at h
    rw [uniq,ih h.2, List.filter_eq_self.mpr]
    intro x hx
    have : x ≠ a := fun e => h.1 (e ▸ hx)
    simp [this]

/-- 组合按原序取子列。 -/
def selections : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, x::xs => (selections n xs).map (x::·) ++ selections (n+1) xs

theorem mem_selections (n : Nat) (xs v : List α) :
    v ∈ selections n xs ↔ v.length = n ∧ v.Sublist xs := by
  induction xs generalizing n v with
  | nil => cases n <;> cases v <;> simp [selections]
  | cons x xs ih =>
    cases n with
    | zero => cases v <;> simp [selections]
    | succ n =>
      rw [selections,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
      simp only [ih]
      constructor
      · rintro (⟨r,⟨len,sub⟩,rfl⟩|⟨len,sub⟩)
        · exact ⟨by simp [len], .inr ⟨r,rfl,sub⟩⟩
        · exact ⟨len, .inl sub⟩
      · rintro ⟨len,sub|⟨r,rfl,sub⟩⟩
        · exact .inr ⟨len,sub⟩
        · exact .inl ⟨r,⟨by simpa using len,sub⟩,rfl⟩

/-- 用杨辉三角计算索引的块大小，不展开组合。 -/
def row : Nat → List Nat
  | 0 => [1]
  | m+1 =>
    let r := row m
    1 :: (List.range (m+1)).map (fun i => r[i]?.getD 0 + r[i+1]?.getD 0)

def binom (m n : Nat) : Nat := (row m)[n]?.getD 0

@[simp] theorem row_length (m : Nat) : (row m).length = m+1 := by
  cases m <;> simp [row]

@[simp] theorem binom_zero (m : Nat) : binom m 0 = 1 := by cases m <;> rfl

theorem binom_succ (m n : Nat) : binom (m+1) (n+1) = binom m n + binom m (n+1) := by
  by_cases h : n < m+1
  · unfold binom
    rw [row,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_range h]
    rfl
  · unfold binom
    rw [List.getElem?_eq_none (by rw [row_length]; omega),
      List.getElem?_eq_none (by rw [row_length]; omega),
      List.getElem?_eq_none (by rw [row_length]; omega)]
    rfl

theorem selections_length (n : Nat) (xs : List α) :
    (selections n xs).length = binom xs.length n := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => simp [selections]
    | succ n => simp [selections,ih,binom_succ]

def selectionAt : Nat → List α → Nat → Option (List α)
  | 0, _, i => [[]][i]?
  | _+1, [], _ => none
  | n+1, x::xs, i =>
    let k := binom xs.length n
    if i < k then (selectionAt n xs i).map (x::·)
    else selectionAt (n+1) xs (i-k)

theorem selectionAt_eq (n : Nat) (xs : List α) (i : Nat) :
    selectionAt n xs i = (selections n xs)[i]? := by
  induction xs generalizing n i with
  | nil => cases n <;> simp [selectionAt,selections]
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [selections,List.getElem?_append,List.length_map,selections_length,
          List.getElem?_map,selectionAt,ih,ih]

/-- 不放回的有序抽取。对外入口先把值集去重。 -/
def injections [DecidableEq α] : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap (fun x => (injections n (xs.erase x)).map (x::·))

theorem mem_injections [DecidableEq α] (n : Nat) (xs v : List α) (h : xs.Nodup) :
    v ∈ injections n xs ↔ v.length = n ∧ v.Nodup ∧ v ⊆ xs := by
  induction n generalizing xs v with
  | zero => cases v <;> simp [injections]
  | succ n ih =>
    cases v with
    | nil => simp [injections]
    | cons a v =>
      simp only [injections,List.mem_flatMap,List.mem_map,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,List.nodup_cons,List.cons_subset]
      constructor
      · rintro ⟨_,ha,_,ht,rfl,rfl⟩
        obtain ⟨len,nd,sub⟩ := (ih _ _ (h.erase _)).mp ht
        exact ⟨len,⟨fun hm => h.not_mem_erase (sub hm),nd⟩,
          ⟨ha,fun _ hm => List.mem_of_mem_erase (sub hm)⟩⟩
      · rintro ⟨len,⟨na,nd⟩,⟨ha,sub⟩⟩
        refine ⟨a,ha,v,(ih _ _ (h.erase a)).mpr ⟨len,nd,?_⟩,rfl,rfl⟩
        intro x hx
        have ne : x ≠ a := fun e => na (e ▸ hx)
        exact (List.mem_erase_of_ne ne).mpr (sub hx)

def falling (m n : Nat) : Nat :=
  match n with
  | 0 => 1
  | k+1 => m * falling (m-1) k

theorem injections_length [DecidableEq α] (n : Nat) (xs : List α) :
    (injections n xs).length = falling xs.length n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [injections,falling]
    apply uniform_length
    intro x hx
    rw [List.length_map,ih,List.length_erase_of_mem hx]

def injectionAt [DecidableEq α] : Nat → List α → Nat → Option (List α)
  | 0, _, i => [[]][i]?
  | n+1, xs, i =>
    let k := falling (xs.length-1) n
    xs[i/k]?.bind fun x => (injectionAt n (xs.erase x) (i%k)).map (x::·)

theorem injectionAt_eq [DecidableEq α] (n : Nat) (xs : List α) (i : Nat) :
    injectionAt n xs i = (injections n xs)[i]? := by
  induction n generalizing xs i with
  | zero => rfl
  | succ n ih =>
    rw [injections,uniform_index _ _ (falling (xs.length-1) n) _ i]
    · simp only [injectionAt,ih,List.getElem?_map]
    · intro x hx
      rw [List.length_map,injections_length,List.length_erase_of_mem hx]

end Rule.Space
