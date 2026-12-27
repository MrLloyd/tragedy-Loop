import Model.Engine
namespace Forward

theorem guesses_iff (xs ys : List String) (n : Nat) :
    ys ∈ guesses xs n ↔ ys.length = n ∧ ∀ a ∈ ys, a ∈ xs := by
  induction n generalizing ys with
  | zero => cases ys <;> simp [guesses]
  | succ n ih =>
    cases ys with
    | nil => simp [guesses]
    | cons y ys =>
      simp [guesses,ih]
      simp [and_comm, and_left_comm, and_assoc]

theorem member_iff (i : Instruction) (l : Label) :
    l ∈ i.labels ↔ (i.apply? l).isSome = true := by
  cases i <;> cases l <;> simp [Instruction.labels, Instruction.apply?, orders]
  · simp [and_or_left, and_comm, eq_comm]
  · rename_i v
    cases v <;> simp [Instruction.apply?]
    constructor
    · rintro ⟨_,ha,_,hb,h,rfl,rfl⟩
      exact ⟨⟨h,ha⟩,hb⟩
    · rintro ⟨⟨h,ha⟩,hb⟩
      exact ⟨_,ha,_,hb,h,rfl,rfl⟩
  · rename_i v
    cases v <;> simp [Instruction.apply?,guesses_iff]
    simp [and_assoc, and_left_comm, and_comm, eq_comm]
  · rename_i o
    cases o <;> simp

theorem project_append (i : String) (xs ys : List Message) :
    project i (xs ++ ys) = project i xs ++ project i ys := by
  simp [project]

theorem step_observe (s : State) (i : String) (hi : i ∈ allSeats) (l : Label) (d : Change) :
    observe (appendEdge s l d) i (s.log.length+1) =
    some (firstView s.config i,(s.log.flatMap fun e => project i e.messages) ++ project i d.2) := by
  simp [observe,appendEdge,hi,List.take_of_length_le (by simp : (s.log ++ [Entry.mk l d.2 d.1]).length ≤ s.log.length + 1)]

theorem past_observe (s : State) (i : String) (l : Label) (d : Change) (n : Nat)
    (h : n ≤ s.log.length) :
    observe (appendEdge s l d) i n = observe s i n := by
  simp [observe,appendEdge,h,Nat.le_succ_of_le h,List.take_append_of_le_length h]
end Forward
