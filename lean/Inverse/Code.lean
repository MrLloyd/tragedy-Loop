import Init

/-!
全域枚举的下标。每个有限字符串都有一个自然数下标，包括空串和含
U+0000 的串。进制取 Lean 字符底层 UInt32 的大小，不限制串长。
不要求每个下标都是规范码，也不要求解出的文本一定符合正向协议。
-/
namespace Inverse

private def pack : List Char → Nat
  | [] => 0
  | c :: cs => c.toNat + 4294967296 * pack cs + 1

private def unpack : Nat → List Char
  | 0 => []
  | n + 1 => Char.ofNat (n % 4294967296) :: unpack (n / 4294967296)
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

private theorem unpack_pack (cs : List Char) : unpack (pack cs) = cs := by
  induction cs with
  | nil => rw [pack, unpack]
  | cons c cs ih =>
    have h : c.toNat < 4294967296 := c.val.toNat_lt
    rw [pack, unpack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Char.ofNat_toNat,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h, Nat.zero_add, ih]

def encode (s : String) : Nat := pack s.toList

def decode (i : Nat) : String := String.mk (unpack i)

theorem decode_encode (s : String) : decode (encode s) = s := by
  rw [decode, encode, unpack_pack]
  rfl

theorem covers (s : String) : ∃ i : Nat, decode i = s :=
  ⟨encode s, decode_encode s⟩

end Inverse
