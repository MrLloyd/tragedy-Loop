import Proof.Transition
namespace Forward

private theorem sliceBy_eq {α : Type} (xs : List α) (n offset size : Nat) (f : Nat → α)
    (hlen : xs.length = n) (hf : ∀ i, i < n → xs[i]? = some (f i)) :
    sliceBy n offset size f = (xs.drop offset).take size := by
  apply List.ext_getElem
  · simp [sliceBy,hlen]
  intro i _ hi
  simp only [List.length_take,List.length_drop,hlen] at hi
  have h : offset + i < n := by omega
  have he := hf (offset+i) h
  rw [List.getElem?_eq_getElem (by omega)] at he
  simp only [sliceBy,List.getElem_map,List.getElem_range,List.getElem_take,List.getElem_drop]
  exact (Option.some.inj he).symm

private theorem cart_length {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.flatMap fun x => ys.map (f x)).length = xs.length * ys.length := by
  induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]

private theorem cart_index {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ)
    (hy : 0 < ys.length) (i : Nat) :
    (xs.flatMap fun x => ys.map (f x))[i]? =
      xs[i / ys.length]?.bind (fun a => ys[i % ys.length]?.map (f a)) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    by_cases h : i < ys.length
    · rw [List.getElem?_append_left (by simpa), Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
      simp
    · have h' := Nat.le_of_not_gt h
      rw [List.getElem?_append_right (by simpa),List.length_map,ih,
          Nat.div_eq_sub_div hy h',Nat.mod_eq_sub_mod h',List.getElem?_cons_succ]

theorem guesses_length (xs : List String) (n : Nat) :
    (guesses xs n).length = xs.length ^ n := by
  induction n with
  | zero => simp [guesses]
  | succ n ih => rw [guesses,cart_length xs (guesses xs n) List.cons,ih,Nat.pow_succ,Nat.mul_comm]

theorem digitWord_index (xs : List String) (n i : Nat) (h : i < xs.length ^ n) :
    (guesses xs n)[i]? = some (digitWord xs n i) := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by simpa using h
    simp [this,guesses,digitWord]
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at h
    have pos : 0 < xs.length ^ n := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
    have lt := (Nat.div_lt_iff_lt_mul pos).mpr h
    rw [guesses,cart_index xs (guesses xs n) List.cons (by rw [guesses_length]; exact pos),
        guesses_length,List.getElem?_eq_getElem lt,ih _ (Nat.mod_lt _ pos),digitWord,
        List.getElem?_eq_getElem lt]
    rfl

theorem page_exact (i : Instruction) (offset size : Nat) :
    i.page offset size = (i.labels.drop offset).take size := by
  cases i with
  | grid g xs ys valid run =>
    rw [Instruction.page]
    apply sliceBy_eq
    · exact cart_length xs ys (fun x y => Label.pick g (.play x y))
    · intro j h
      have pos : 0 < ys.length := List.length_pos_iff.mpr valid.2
      have hx := (Nat.div_lt_iff_lt_mul pos).mpr h
      have hy := Nat.mod_lt j pos
      simp only [Instruction.labels,cart_index xs ys _ pos,List.getElem?_eq_getElem hx,
        List.getElem?_eq_getElem hy]
      rfl
  | power g k xs n valid run =>
    rw [Instruction.page]
    apply sliceBy_eq
    · simp [Instruction.labels,guesses_length]
    · intro j h
      simp [Instruction.labels,digitWord_index xs n j h]
  | _ => rfl

theorem successors_exact (s : State) (offset size : Nat) :
    successors s offset size = (do
      let ls ← enabled s
      ((ls.drop offset).take size).mapM (step s)) := by
  unfold successors enabled
  cases e : instruction s <;> simp [Bind.bind,Except.bind,Except.map,page_exact]

end Forward
