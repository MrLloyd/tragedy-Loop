import Space.Plan

namespace Rule.Space

variable {κ υ : Type} [DecidableEq κ]

def reserved (p : Plan) (rs : Bag κ υ) (c : Cell κ) : Result Nat :=
  number p.available c.stock (mass rs (.dec c.key))

def transfer (p : Plan) (rs : Bag κ υ) (c : Cell κ) (z : κ) : Result Nat := do
  number p.transfer (← reserved p rs c) (mass rs (.shift c.key z))

def allowed (p : Plan) (b : Pool κ υ) (rs : Bag κ υ) (c : Cell κ) : Result Bool := do
  let zs := targets b rs c
  let asked := (zs.map fun z => mass rs (.shift c.key z)).sum
  predicate p.permitted zs.length asked (← reserved p rs c)

def credits (p : Plan) (b : Pool κ υ) (rs : Bag κ υ) (k : κ) : Result Nat :=
  b.limits.foldlM (fun n g => if k ∈ g.keys then number p.credit n g.cap (total b.cells g)
    else .ok n) (mass rs (.inc k))

/-- 仅计算一个候选值，不写回冻结池。按同一去向合计重数。 -/
def account (p : Plan) (b : Pool κ υ) (rs : Bag κ υ) (c : Cell κ) : Result (Cell κ) := do
  let sentValues ← (targets b rs c).mapM (transfer p rs c)
  let received ← b.cells.mapM fun src => transfer p rs src c.key
  let n ← number p.close (← reserved p rs c) sentValues.sum received.sum (← credits p b rs c.key)
  let finalValue ← match c.cap with
    | none => .ok n
    | some k => number p.cap n k
  return {c with stock := finalValue}

def calculate (p : Plan) (b : Pool κ υ) (rs : Bag κ υ) : Result (List (Cell κ)) := do
  let admissible ← b.cells.mapM (allowed p b rs)
  if !admissible.all id then throw "资源约束不满足"
  let xs ← b.cells.mapM (account p b rs)
  if !b.limits.all (fun g => total xs g ≤ g.cap) then throw "共享容量冲突"
  return xs

theorem reserved_eq (rs : Bag κ υ) (c : Cell κ) :
    reserved allocation rs c = .ok (stock rs c) := allocation_available _ _

theorem transfer_eq (rs : Bag κ υ) (c : Cell κ) (z : κ) :
    transfer allocation rs c z = .ok (sent rs c z) := by
  simp only [transfer,reserved_eq,Bind.bind,Except.bind,allocation_transfer,sent]

theorem allowed_eq (b : Pool κ υ) (rs : Bag κ υ) (c : Cell κ) :
    allowed allocation b rs c = .ok (decide (enough b rs c)) := by
  simp only [allowed,reserved_eq,Bind.bind,Except.bind,allocation_permitted]
  rfl

theorem credits_eq (b : Pool κ υ) (rs : Bag κ υ) (k : κ) :
    credits allocation b rs k = .ok (credit b rs k) := by
  unfold credits credit
  simp only [allocation_credit]
  generalize b.limits = gs
  generalize mass rs (.inc k) = n
  induction gs generalizing n with
  | nil => rfl
  | cons a gs ih =>
    by_cases h : k ∈ a.keys <;>
      simp only [List.foldlM_cons,List.foldl_cons,h,if_true,if_false,allocation_credit,
        Bind.bind,Except.bind,ih]

private theorem map_success {α β : Type} {f : α → Result β} {g : α → β}
    (h : ∀ x, f x = .ok (g x)) (xs : List α) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mapM_cons,List.map_cons,h,ih,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem account_eq (b : Pool κ υ) (rs : Bag κ υ) (c : Cell κ) :
    account allocation b rs c = .ok (balance b rs c) := by
  unfold account
  rw [map_success (transfer_eq rs c),map_success (f := fun src => transfer allocation rs src c.key)
    (g := fun src => sent rs src c.key) (fun src => transfer_eq rs src c.key)]
  cases h : c.cap <;>
    simp only [reserved_eq,credits_eq,allocation_close,allocation_cap,Bind.bind,Except.bind,
      Pure.pure,Except.pure,h,balance,outgoing,incoming,Option.getD,Nat.min_self]

def Supply (b : Pool κ υ) (rs : Bag κ υ) : Prop :=
  (∀ c ∈ b.cells, enough b rs c) ∧ (∀ g ∈ b.limits, total (computed b rs) g ≤ g.cap)

theorem calculate_iff (b : Pool κ υ) (rs : Bag κ υ) (xs : List (Cell κ)) :
    calculate allocation b rs = .ok xs ↔ Supply b rs ∧ xs = computed b rs := by
  unfold calculate
  rw [map_success (g := fun c => decide (enough b rs c)) (allowed_eq b rs),
      map_success (account_eq b rs)]
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,MonadExceptOf.throw,Except.error,
    Bool.not_eq_true',List.all_map,Function.comp_def,id_eq,Supply,computed]
  split
  · rename_i h
    have no : ¬ ∀ c ∈ b.cells, enough b rs c := by
      intro hh
      have : b.cells.all (fun c => decide (enough b rs c)) = true := by simpa using hh
      simp [this] at h
    simp [no]
  · rename_i h
    simp at h
    split
    · rename_i bad
      simp at bad
      obtain ⟨g,hg,contra⟩ := bad
      simp
      exact fun _ h => False.elim ((Nat.not_le_of_gt contra) (h g hg))
    · rename_i good
      simp at good
      simp only [Except.ok.injEq]
      exact ⟨fun eq => ⟨⟨h,good⟩,eq.symm⟩,fun eq => eq.2.symm⟩

end Rule.Space
