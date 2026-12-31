import Protagonist.ModuleCleanValue

/-! 关键字串的封闭性。二元拼接产生的是普通文本，不能用来证明任意文本无分号。
    当所有键种都受检查时禁用这一算子；自然数的十进制由反读恒等排除分号。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Space

def scan (select : String → Bool) (field : Rule.View → String → Bool) (call : String → Bool) :
    E → Bool
  | .lit x => checks select x
  | .var _ => true
  | .field w k => field w k
  | .un _ x => scan select field call x
  | .bin op x y => (op != .joinText || !select "文本") &&
      scan select field call x && scan select field call y
  | .cond _ x y => scan select field call x && scan select field call y
  | .bind _ x b => scan select field call x && scan select field call b
  | .fold _ _ xs z b =>
      scan select field call xs && scan select field call z && scan select field call b
  | .call k x => call k && scan select field call x

theorem checks_pack {select xs} (k t) (values : xs.all (checks select) = true) :
    checks select (V.pack k t xs) = true := by
  rw [V.pack,checks_many]
  apply List.all_eq_true.mpr
  intro v mem
  apply List.all_eq_true.mp values v
  cases k <;> simpa [arrange] using mem

theorem checks_decimal (select : String → Bool) (n : Nat) :
    checks select (.key "文本" (toString n)) = true := by
  have eq : toString n ≠ ";" := by
    intro h
    have read := decimal_index n
    have no : ";".toNat? = none := by
      rw [String.toNat?,String.isNat,String.all,String.any,String.anyAux.eq_1]
      rfl
    rw [h,no] at read
    contradiction
  simp [checks,eq]

theorem checks_unary {select : String → Bool} {op : Unary} {x v}
    (allText : select "文本" = true → ∀ k, select k = true)
    (left : checks select x = true) (opOk : op.apply x = .ok v) :
    checks select v = true := by
  cases op with
  | text =>
    cases x <;> cases opOk
    · exact checks_decimal _ _
    · by_cases txt : select "文本" = true
      · simp only [checks,allText txt,Bool.not_true,Bool.false_or] at left ⊢
        exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp left).1,by simp⟩
      · simp [checks,txt]
  | one => cases opOk; simp [left]
  | just => cases opOk;exact left
  | cast =>
    cases x <;> cases opOk
    apply checks_pack
    rwa [checks_many] at left
  | range =>
    cases x <;> cases opOk
    simp [checks_many,checks]
  | fst => cases x <;> cases opOk;exact (Bool.and_eq_true_iff.mp left).1
  | snd => cases x <;> cases opOk;exact (Bool.and_eq_true_iff.mp left).2
  | _ => cases x <;> cases opOk <;> rfl

theorem checks_binary {select : String → Bool} {op : Binary} {x y v}
    (permit : (op != .joinText || !select "文本") = true)
    (left : checks select x = true) (right : checks select y = true)
    (opOk : op.apply x y = .ok v) : checks select v = true := by
  cases op with
  | joinText =>
    cases x <;> cases y <;> try contradiction
    rw [Binary.apply] at opOk
    split at opOk <;> cases opOk
    simp only [bne_self_eq_false,Bool.false_or] at permit
    simp only [checks,permit,Bool.true_or]
  | pair => cases opOk; simp [checks,left,right]
  | eq => cases opOk;rfl
  | append =>
    cases x <;> cases y <;> cases opOk
    apply checks_pack
    simp only [checks_many] at left right
    simp [left,right]
  | member | count => cases x <;> cases opOk <;> rfl
  | replicate => cases x <;> cases opOk; simp [right]
  | getD => cases x <;> cases opOk <;> first | exact left | exact right
  | index =>
    cases x <;> try contradiction
    rename_i kind ty xs
    cases kind <;> cases y <;> try contradiction
    rename_i i
    cases opOk
    rw [checks_many] at left
    cases get : xs[i]? with
    | none => rfl
    | some x => exact List.all_eq_true.mp left x (List.mem_of_getElem? get)
  | div | mod =>
    cases x <;> cases y <;> cases opOk
    all_goals split <;> rfl
  | _ => cases x <;> cases y <;> cases opOk <;> rfl

end Joint.ModuleSupport.Delta
