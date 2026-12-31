import Protagonist.ModuleGrant

/-! 面、日与来源轴共用十进制下标。证明任意下标的回读，避免把日数、卡数
    或串长度限制到一组测试规模。 -/
namespace Joint.ModuleSupport
open String

private theorem get_after (xs ys : List Char) (c : Char) (i p : Pos)
    (atPos : p.byteIdx = i.byteIdx + utf8ByteSize.go xs) :
    utf8GetAux (xs ++ c :: ys) i p = c := by
  induction xs generalizing i with
  | nil =>
    have eq := Pos.ext (show p.byteIdx = i.byteIdx by simpa [utf8ByteSize.go] using atPos)
    simp [utf8GetAux,eq]
  | cons x xs ih =>
    rw [utf8ByteSize.go] at atPos
    have pos := x.utf8Size_pos
    have ne : i ≠ p := by intro eq; subst p; omega
    simp only [List.cons_append,utf8GetAux,ne,↓reduceIte]
    apply ih
    rw [Pos.addChar_byteIdx]
    omega

private theorem bytes_add (xs ys : List Char) :
    utf8ByteSize.go (xs ++ ys) = utf8ByteSize.go xs + utf8ByteSize.go ys := by
  induction xs with
  | nil => simp [utf8ByteSize.go]
  | cons x xs ih => rw [List.cons_append,utf8ByteSize.go,ih,utf8ByteSize.go]; omega

private def digitStep (n : Nat) (c : Char) := n * 10 + (c.toNat - '0'.toNat)

private theorem digits_read (s : String) (xs ys : List Char) (i : Pos) (n : Nat)
    (row : s = ⟨xs ++ ys⟩) (start : i.byteIdx = utf8ByteSize.go xs)
    (digits : ∀ c ∈ ys, c.isDigit = true) :
    String.foldlAux digitStep s s.endPos i n = ys.foldl digitStep n ∧
    s.anyAux s.endPos (!·.isDigit) i = false := by
  have len : s.endPos.byteIdx = i.byteIdx + utf8ByteSize.go ys := by
    rw [row,start,endPos,utf8ByteSize,bytes_add]
  induction ys generalizing i xs n with
  | nil =>
    have no : ¬i < s.endPos := by simp [Pos.lt_iff,len,utf8ByteSize.go]
    rw [String.foldlAux.eq_1,String.anyAux.eq_1,dif_neg no,dif_neg no]
    exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    rw [utf8ByteSize.go] at len
    have pos := c.utf8Size_pos
    have before : i < s.endPos := by rw [Pos.lt_iff];omega
    have get : s.get i = c := by
      rw [row,String.get]
      apply get_after
      simp [start]
    have advance : (s.next i).byteIdx = utf8ByteSize.go (xs ++ [c]) := by
      rw [String.next,get,Pos.addChar_byteIdx,start,bytes_add]
      simp [utf8ByteSize.go]
    have more := ih (xs ++ [c]) (s.next i) (digitStep n c)
      (by simpa using row) advance (fun a h => digits a (List.mem_cons_of_mem _ h))
      (by rw [String.next,get,Pos.addChar_byteIdx];omega)
    rw [String.foldlAux.eq_1,String.anyAux.eq_1,dif_pos before,dif_pos before]
    simpa only [get,List.foldl_cons,digits c List.mem_cons_self,Bool.not_true,
      Bool.false_eq_true,↓reduceIte] using more

private theorem one_digit (n : Nat) (lt : n < 10) :
    n.digitChar.isDigit = true ∧ n.digitChar.toNat - '0'.toNat = n := by
  have small : ∀ k : Fin 10, k.val.digitChar.isDigit = true ∧
      k.val.digitChar.toNat - '0'.toNat = k.val := by decide
  exact small ⟨n,lt⟩

private theorem decimal (fuel n : Nat) (tail : List Char) (lt : n < fuel)
    (ok : ∀ c ∈ tail, c.isDigit = true) :
    let xs := Nat.toDigitsCore 10 fuel n tail
    0 < utf8ByteSize.go xs ∧ (∀ c ∈ xs, c.isDigit = true) ∧
      xs.foldl digitStep 0 = tail.foldl digitStep n := by
  induction fuel generalizing n tail with
  | zero => omega
  | succ fuel ih =>
    rw [Nat.toDigitsCore]
    have d := one_digit (n%10) (by omega)
    have good : ∀ c ∈ (n%10).digitChar :: tail, c.isDigit = true := by
      intro c h
      rcases List.mem_cons.mp h with rfl|h
      · exact d.1
      · exact ok c h
    have step : digitStep (n / 10) (n%10).digitChar = n := by
      rw [digitStep,d.2];omega
    dsimp only
    split
    · rename_i zero
      rw [zero] at step
      exact ⟨by rw [utf8ByteSize.go]; exact Nat.add_pos_right _ (Char.utf8Size_pos _),
        good,by rw [List.foldl_cons,step]⟩
    · have more := ih (n/10) _ (by omega) good
      simpa only [List.foldl_cons,step] using more

theorem decimal_index (n : Nat) : (toString n).toNat? = some n := by
  let s := (Nat.toDigits 10 n).asString
  obtain ⟨pos,all,read⟩ := decimal (n+1) n [] (by omega) (by simp)
  have facts := digits_read s [] (Nat.toDigits 10 n) 0 0 rfl rfl all
  have nonempty : s.isEmpty = false := by
    have ne : s.endPos ≠ 0 := fun h => Nat.ne_of_gt pos (congrArg String.Pos.byteIdx h)
    simp [String.isEmpty,ne]
  change s.toNat? = some n
  have valid : s.isNat = true := by
    simp only [String.isNat,nonempty,String.all,String.any,facts.2]
    rfl
  rw [String.toNat?,if_pos valid]
  exact congrArg some (facts.1.trans read)

theorem number_index {n i : Nat} (lt : i < n) : toString i ∈ numbers n :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩

theorem index_read {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {a : α}
    (mem : a ∈ xs) : xs[xs.idxOf a]? = some a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.idxOf_cons]
    by_cases h : x = a
    · simp [h]
    · rw [show (x == a) = false by simp [h]]
      exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm h))

end Joint.ModuleSupport
