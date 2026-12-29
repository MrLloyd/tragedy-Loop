import Protagonist.Family

/-! 全域地址中的原串。长度另占一维，末尾的零字符也是原写法的一部分。
数位可有别名，覆盖定理只需给出每一串的一份编码。 -/
namespace Joint

private def letters : Nat → Nat → List Char
  | 0, _ => []
  | n+1, code =>
    Char.ofNat (code % UInt32.size) :: letters n (code / UInt32.size)

def writing (len code : Nat) : String := String.mk (letters len code)

private theorem letters_surj (xs : List Char) : ∃ code, letters xs.length code = xs := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons c xs ih =>
    obtain ⟨tail,back⟩ := ih
    have bound : c.toNat < UInt32.size := c.val.toNat_lt_size
    obtain ⟨code,_,first,rest⟩ := Family.encode bound (Nat.lt_succ_self tail)
    exact ⟨code, by simp only [List.length_cons,letters,first,rest,Char.ofNat_toNat,back]⟩

theorem writing_surj (w : String) : ∃ len code, writing len code = w := by
  cases w with
  | mk xs =>
    obtain ⟨code,back⟩ := letters_surj xs
    exact ⟨xs.length,code,congrArg String.mk back⟩

end Joint
