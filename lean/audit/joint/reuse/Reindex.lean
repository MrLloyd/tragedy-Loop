import Protagonist.StepReuse

/- 在验收层量化桶定位函数。只比较表的外延，不构造另一条求解链。 -/
namespace Audit.Reindex
open Joint.StepReuse

abbrev Index (o : Owner) (h : Hashable Key) :=
  @Std.DHashMap Key (Cell o) inferInstance h

variable {o : Owner} {h g : Hashable Key}

theorem cell (k : Key) (x y : Cell o k) : x = y := by
  cases x; cases y
  simp_all

theorem insert_iff (m : Index o h) (k i : Key) (v : Cell o k) (u : Cell o i) :
    (m.insert i u).get? k = some v ↔
      (⟨k,v⟩ : (a : Key) × Cell o a) = ⟨i,u⟩ ∨ m.get? k = some v := by
  by_cases e : i = k
  · subst i
    rw [cell k u v]
    simp
  · have ne : (⟨k,v⟩ : (a : Key) × Cell o a) ≠ ⟨i,u⟩ :=
      fun q => e (congrArg Sigma.fst q).symm
    simp [Std.DHashMap.get?_insert, e, ne]

theorem fold_iff (m : Index o h) (xs : List ((i : Key) × Cell o i))
    (k : Key) (v : Cell o k) :
    (xs.foldl (fun t x => t.insert x.1 x.2) m).get? k = some v ↔
    ⟨k,v⟩ ∈ xs ∨ m.get? k = some v := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    cases x
    rw [List.foldl_cons,ih,insert_iff,List.mem_cons]
    rw [or_assoc, or_left_comm]

def moveTo (other : Hashable Key) (m : Index o h) : Index o other :=
  m.toList.foldl (fun t x => t.insert x.1 x.2)
    (@Std.DHashMap.emptyWithCapacity Key (Cell o) inferInstance other 8)

theorem get_move (m : Index o h) (other : Hashable Key) (k : Key) :
    (moveTo other m).get? k = m.get? k := by
  have test (v : Cell o k) : (moveTo other m).get? k = some v ↔ m.get? k = some v := by
    unfold moveTo
    rw [fold_iff, Std.DHashMap.mem_toList_iff_get?_eq_some,
        Std.DHashMap.get?_emptyWithCapacity]
    simp
  cases a : m.get? k with
  | some v => exact (test v).mpr a
  | none =>
    cases b : (moveTo other m).get? k with
    | none => rfl
    | some v => exact absurd (a.symm.trans ((test v).mp b)) (by simp)

theorem round_trip (m : Index o h) (other : Hashable Key) (k : Key) :
    (moveTo h (moveTo other m)).get? k = m.get? k := by
  rw [get_move, get_move]

theorem writes (m : Index o h) (n : Index o g)
    (same : ∀ k, m.get? k = n.get? k) (xs : List ((i : Key) × Cell o i)) (k : Key) :
    (xs.foldl (fun t x => t.insert x.1 x.2) m).get? k =
    (xs.foldl (fun t x => t.insert x.1 x.2) n).get? k := by
  induction xs generalizing m n with
  | nil => exact same k
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    intro j
    rw [Std.DHashMap.get?_insert, Std.DHashMap.get?_insert, same j]

variable {b : Bool} {p : Scope o b}

theorem request_projection (t : Trial p) (a : Address) (k j : Key) (other : Hashable Key) :
    (moveTo other (commit (request t a k).2)).get? j =
      if h : k = j then some (h ▸ (request t a k).1.answer)
      else (moveTo other (commit t)).get? j := by
  rw [get_move,get_move,committedScope,committedScope,afterScope]

theorem hit_flag (t : Trial p) (a : Address) (k : Key) (other : Hashable Key) :
    (request t a k).1.miss = ((moveTo other (commit t)).get? k).isNone := by
  rw [get_move, committedScope]
  unfold request
  cases lookup t k <;> rfl

-- 任意表表示上的真实票回放。可重复插入，因为同键的依赖值唯一。
def posted (t : Trial p) : List (Address × Key) → List ((k : Key) × Cell o k)
  | [] => []
  | (a,k) :: xs =>
    let r := request t a k
    ⟨k,r.1.answer⟩ :: posted r.2 xs

def finish (t : Trial p) (xs : List (Address × Key)) :=
  xs.foldl (fun v x => (request v x.1 x.2).2) t

theorem stream (t : Trial p) (m : Index o h)
    (start : ∀ k, m.get? k = lookup t k) (xs : List (Address × Key)) (j : Key) :
    ((posted t xs).foldl (fun u x => u.insert x.1 x.2) m).get? j =
      lookup (finish t xs) j := by
  induction xs generalizing t m with
  | nil => exact start j
  | cons x xs ih =>
    obtain ⟨a,k⟩ := x
    rw [posted, List.foldl_cons]
    apply ih
    intro i
    rw [Std.DHashMap.get?_insert, afterScope, start i]
    by_cases e : k = i
    · subst i
      simp
    · simp [e]

theorem replay_projection (t : Trial p) (other : Hashable Key)
    (xs : List (Address × Key)) (j : Key) :
    ((posted t xs).foldl (fun u x => u.insert x.1 x.2) (moveTo other (commit t))).get? j =
    (moveTo other (commit (finish t xs))).get? j := by
  rw [get_move, committedScope]
  exact stream t _ (fun k => (get_move _ _ k).trans (committedScope t k)) xs j

#print axioms hit_flag
#print axioms stream
#print axioms replay_projection
#print axioms cell
#print axioms insert_iff
#print axioms fold_iff
#print axioms get_move
#print axioms round_trip
#print axioms writes
#print axioms request_projection
end Audit.Reindex
