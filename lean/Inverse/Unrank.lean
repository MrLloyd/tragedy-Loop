import Inverse.CastingPlan

/-! 带来源身份槽的多重集排列。参考列表只用于证明，不由求解器生成。 -/
namespace Inverse.CastingPlan

private theorem distinct_loop (xs acc : List Slot) (ha : acc.Nodup) :
    (List.eraseDups.loop xs acc).Nodup ∧
    ∀ a, a ∈ List.eraseDups.loop xs acc ↔ a ∈ xs ∨ a ∈ acc := by
  induction xs generalizing acc with
  | nil =>
    rw [List.eraseDups.loop]
    exact ⟨List.pairwise_reverse.mpr (List.Pairwise.imp (fun h => Ne.symm h) ha),by simp⟩
  | cons x xs ih =>
    rw [List.eraseDups.loop,List.elem_eq_mem]
    by_cases h : x ∈ acc
    · simp only [h,decide_true]
      refine ⟨(ih acc ha).1,fun a => ?_⟩
      rw [(ih acc ha).2,List.mem_cons]
      by_cases eq : a = x
      · subst a; simp [h]
      · simp [eq]
    · simp only [h,decide_false]
      obtain ⟨nd,m⟩ := ih (x :: acc) (List.nodup_cons.mpr ⟨h,ha⟩)
      exact ⟨nd,by intro a; simp only [m,List.mem_cons,or_assoc,or_left_comm,or_comm]⟩

private theorem distinct (xs : List Slot) : xs.eraseDups.Nodup :=
  (distinct_loop xs [] (by simp)).1

private theorem support {x : Slot} {xs : List Slot} : x ∈ xs.eraseDups ↔ x ∈ xs := by
  simpa [List.eraseDups] using (distinct_loop xs [] (by simp)).2 x

/-- 首项依原始列表第一次出现的次序分块，每次仅删一个同类槽。 -/
def arrangements : Nat → List Slot → List (List Slot)
  | 0, _ => [[]]
  | n+1, ss => ss.eraseDups.flatMap fun s =>
    (arrangements n (ss.erase s)).map (s :: ·)

theorem arrangements_nodup (n : Nat) (ss : List Slot) : (arrangements n ss).Nodup := by
  induction n generalizing ss with
  | zero => simp [arrangements]
  | succ n ih =>
    rw [arrangements]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro s _
      exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun h eq => h (List.cons.inj eq).2) (ih (ss.erase s)))
    · refine List.Pairwise.imp ?_ (distinct ss)
      intro a b ne x hx y hy eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj eq).1

theorem mem_arrangements {n : Nat} {ss ys : List Slot} (len : ss.length = n) :
    ys ∈ arrangements n ss ↔ ys.Perm ss := by
  induction n generalizing ss ys with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    simp [arrangements]
  | succ n ih =>
    rw [arrangements,List.mem_flatMap]
    constructor
    · rintro ⟨a,m,q⟩
      obtain ⟨rest,hr,rfl⟩ := List.mem_map.mp q
      have mem := support.mp m
      have size : (ss.erase a).length = n := by
        rw [List.length_erase_of_mem mem,len,Nat.add_sub_cancel]
      exact ((ih size).mp hr |>.cons a).trans (List.perm_cons_erase mem).symm
    · intro p
      cases ys with
      | nil => have := p.length_eq; simp [len] at this
      | cons a rest =>
        have mem : a ∈ ss := p.mem_iff.mp List.mem_cons_self
        have size : (ss.erase a).length = n := by
          rw [List.length_erase_of_mem mem,len,Nat.add_sub_cancel]
        have tail := p.erase a
        rw [List.erase_cons_head] at tail
        exact ⟨a,support.mpr mem,List.mem_map.mpr ⟨rest,(ih size).mpr tail,rfl⟩⟩

/- 分母允许保留重数已降为零的类别，因 0! = 1。这样递归时可以固定同一份类别表。 -/
private def denominator (ss : List Slot) : List Slot → Nat
  | [] => 1
  | x :: xs => fac (ss.count x) * denominator ss xs

private theorem denominator_fold (ss xs : List Slot) (d : Nat) :
    xs.foldl (fun b s => b * fac (ss.count s)) d = d * denominator ss xs := by
  induction xs generalizing d with
  | nil => simp [denominator]
  | cons x xs ih => rw [List.foldl_cons,ih,denominator,Nat.mul_assoc]

private theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem denominator_pos (ss xs : List Slot) : 0 < denominator ss xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih => exact Nat.mul_pos (fac_pos _) ih

private theorem keep_denominator (ss : List Slot) {xs : List Slot} {x : Slot} (h : x ∉ xs) :
    denominator ss xs = denominator (ss.erase x) xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have ne : y ≠ x := by rintro rfl; exact h List.mem_cons_self
    have tail : x ∉ ys := fun m => h (List.mem_cons_of_mem _ m)
    rw [denominator,denominator,List.count_erase_of_ne ne,ih tail]

private theorem erase_denominator {ss xs : List Slot} {x : Slot}
    (mem : x ∈ ss) (inKeys : x ∈ xs) (nd : xs.Nodup) :
    denominator ss xs = ss.count x * denominator (ss.erase x) xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    have ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [denominator,denominator]
    by_cases eq : y = x
    · subst y
      have pos := List.count_pos_iff.mpr mem
      rw [List.count_erase_self,keep_denominator ss fresh]
      cases h : ss.count x with
      | zero => omega
      | succ k => rw [fac,Nat.add_sub_cancel,Nat.mul_assoc]
    · rw [List.count_erase_of_ne eq,ih ((List.mem_cons.mp inKeys).resolve_left (Ne.symm eq)) tail,
        Nat.mul_left_comm]

private theorem sum_counts (ss xs : List Slot) (nd : xs.Nodup) (sub : ss ⊆ xs) :
    (xs.map (fun x => ss.count x)).sum = ss.length := by
  induction ss with
  | nil =>
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,ih (List.nodup_cons.mp nd).2 (by simp)]
      simp
  | cons x ss ih =>
    have step (ys : List Slot) (uniq : ys.Nodup) :
        (ys.map (fun a => (x :: ss).count a)).sum =
          (ys.map (fun a => ss.count a)).sum + if x ∈ ys then 1 else 0 := by
      induction ys with
      | nil => simp
      | cons y ys rec =>
        obtain ⟨fresh,tail⟩ := List.nodup_cons.mp uniq
        rw [List.map_cons,List.sum_cons,rec tail,List.map_cons,List.sum_cons,List.count_cons]
        by_cases eq : x = y
        · subst y; simp [fresh]; omega
        · simp [eq]; omega
    rw [step xs nd,if_pos (sub List.mem_cons_self),
      ih (fun _ m => sub (List.mem_cons_of_mem _ m)),List.length_cons]

private theorem sum_mul (xs : List Slot) (f : Slot → Nat) (d : Nat) :
    (xs.map f).sum * d = (xs.map (fun x => f x * d)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Nat.add_mul,ih]

private theorem factorial_count {n : Nat} {ss : List Slot} (len : ss.length = n)
    (xs : List Slot) (nd : xs.Nodup) (sub : ss ⊆ xs) :
    (arrangements n ss).length * denominator ss xs = fac n := by
  induction n generalizing ss with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    have one (ys : List Slot) : denominator [] ys = 1 := by
      induction ys with
      | nil => rfl
      | cons y ys ih => simp [denominator,fac,ih]
    simp [arrangements,one,fac]
  | succ n ih =>
    rw [arrangements,List.length_flatMap,sum_mul,fac]
    have total := sum_counts ss ss.eraseDups (distinct ss) (fun _ h => support.mpr h)
    rw [len] at total
    rw [← total,sum_mul]
    congr 1
    apply List.map_congr_left
    intro x m
    have mem := support.mp m
    have size : (ss.erase x).length = n := by
      rw [List.length_erase_of_mem mem,len,Nat.add_sub_cancel]
    rw [List.length_map,erase_denominator mem (sub mem) nd,Nat.mul_left_comm,
      ih size (fun _ h => sub (List.mem_of_mem_erase h))]

/-- 阶乘除法整除，其商恰为参考列表长度。 -/
theorem arrangements_length {n : Nat} {ss : List Slot} (len : ss.length = n) :
    (arrangements n ss).length = permutations ss := by
  rw [permutations,denominator_fold,Nat.one_mul,len,
    ← factorial_count len ss.eraseDups (distinct ss) (fun _ h => support.mpr h),
    Nat.mul_div_cancel _ (denominator_pos _ _)]

/-- 每一块等于固定首项、删除一个同类槽后的全部排列，除法无余数。 -/
theorem block_length {n : Nat} {ss : List Slot} (len : ss.length = n+1)
    {x : Slot} (mem : x ∈ ss) :
    permutations ss * ss.count x / (n+1) = (arrangements n (ss.erase x)).length := by
  have size : (ss.erase x).length = n := by
    rw [List.length_erase_of_mem mem,len,Nat.add_sub_cancel]
  have parent := factorial_count len ss.eraseDups (distinct ss) (fun _ h => support.mpr h)
  have child := factorial_count size ss.eraseDups (distinct ss)
    (fun _ h => support.mpr (List.mem_of_mem_erase h))
  rw [arrangements_length len,erase_denominator mem (support.mpr mem) (distinct ss),fac,
    ← child,← Nat.mul_assoc,← Nat.mul_assoc] at parent
  exact Nat.div_eq_of_eq_mul_right (Nat.succ_pos _)
    (Nat.eq_of_mul_eq_mul_right (denominator_pos _ _) parent)

private theorem choose_eq (xs : List Slot) (size : Slot → Nat)
    (pick : Slot → Nat → Option (List Slot)) (choices : Slot → List (List Slot))
    (blocks : ∀ x ∈ xs, size x = (choices x).length)
    (inside : ∀ x ∈ xs, ∀ i, pick x i = (choices x)[i]?) (i : Nat) :
    chooseBlock size pick xs i =
      (xs.flatMap fun x => (choices x).map (x :: ·))[i]? := by
  induction xs generalizing i with
  | nil => simp [chooseBlock]
  | cons x xs ih =>
    rw [chooseBlock,List.flatMap_cons]
    have width : ((choices x).map (x :: ·)).length = size x :=
      by rw [List.length_map,blocks x List.mem_cons_self]
    by_cases h : i < size x
    · rw [List.getElem?_append_left (by rw [width]; exact h),List.getElem?_map]
      simp only [if_pos h,inside x List.mem_cons_self]
    · rw [List.getElem?_append_right (by rw [width]; exact Nat.le_of_not_gt h),width]
      simp only [if_neg h]
      exact ih (fun y m => blocks y (List.mem_cons_of_mem _ m))
        (fun y m => inside y (List.mem_cons_of_mem _ m)) _

/-- 可执行反排与参考列表在每个下标上相等，越界时均为 none。 -/
theorem unrank_eq {n : Nat} {ss : List Slot} (len : ss.length = n) (i : Nat) :
    unrank n ss (permutations ss) i = (arrangements n ss)[i]? := by
  induction n generalizing ss i with
  | zero => cases i <;> simp [unrank,arrangements]
  | succ n ih =>
    rw [unrank,arrangements]
    apply choose_eq _ _ _ (fun x => arrangements n (ss.erase x))
    · exact fun _ m => block_length len (support.mp m)
    · intro x m j
      have mem := support.mp m
      have size : (ss.erase x).length = n := by
        rw [List.length_erase_of_mem mem,len,Nat.add_sub_cancel]
      rw [block_length len mem,arrangements_length size]
      exact ih size j

theorem unrank_success {n : Nat} {ss : List Slot} (len : ss.length = n) (i : Nat) :
    (unrank n ss (permutations ss) i).isSome = true ↔ i < permutations ss := by
  rw [unrank_eq len,isSome_getElem?,arrangements_length len]

theorem unrank_perm {n : Nat} {ss ys : List Slot} (len : ss.length = n) :
    (∃ i, unrank n ss (permutations ss) i = some ys) ↔ ys.Perm ss := by
  simp only [unrank_eq len,← List.mem_iff_getElem?,mem_arrangements len]

theorem unrank_unique {n : Nat} {ss ys : List Slot} {i j : Nat} (len : ss.length = n)
    (left : unrank n ss (permutations ss) i = some ys)
    (right : unrank n ss (permutations ss) j = some ys) : i = j := by
  rw [unrank_eq len] at left right
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp left
  exact List.getElem?_inj hi (arrangements_nodup _ _) (left.trans right.symm)

/-- 每种排列恰占一个合法下标，包括空多重集的唯一排列。 -/
theorem unrank_iff {ss ys : List Slot} :
    ys.Perm ss ↔ ∃ i, i < permutations ss ∧
      unrank ss.length ss (permutations ss) i = some ys ∧
      ∀ j, unrank ss.length ss (permutations ss) j = some ys → j = i := by
  constructor
  · intro perm
    obtain ⟨i,hit⟩ := (unrank_perm rfl).mpr perm
    have bound := (unrank_success (ss := ss) rfl i).mp (by simp [hit])
    exact ⟨i,bound,hit,fun _ h => unrank_unique rfl h hit⟩
  · rintro ⟨i,_,hit,_⟩
    exact (unrank_perm rfl).mp ⟨i,hit⟩

end Inverse.CastingPlan
