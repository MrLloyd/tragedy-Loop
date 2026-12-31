import Protagonist.ModuleEndKeysEval
import Protagonist.ModuleRuleSides

/-! V 的相等判定包含依赖消去。把规则字面量的比较化为两个字符串的
    相等，逐个构造子证明等价后由内核化简原 G9 分支集合。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

def literal : V → String → Bool
  | .key c x,k => c == "规则" && x == k
  | _,_ => false

theorem literal_iff (x : V) (k : String) : literal x k = true ↔ x = .key "规则" k := by
  cases x <;> simp [literal]

def picked (k : String) : Clauses → List E
  | [] => []
  | (ks,x)::more => if ks.any (literal · k) then x::picked k more else picked k more

theorem picked_eq (k : String) (xs : Clauses) : parts k xs = picked k xs := by
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    cases pair
    simp only [parts,picked,ih,List.contains_iff_mem,List.any_eq_true,literal_iff,exists_eq_right]

theorem literals (k : String) : testsFor k = picked k (gates judged) := picked_eq k _

theorem side_range {k : String} (mem : k ∈ sideKeys false)
    (hz : k ≠ "MZ.R8") (hc : k ≠ "MC.R10") : testsFor k = [] := by
  have table : (sideKeys false).all (fun k =>
      k == "MZ.R8" || k == "MC.R10" || (picked k (gates judged)).isEmpty) = true := by decide +kernel
  have yes := List.all_eq_true.mp table _ mem
  rw [literals]
  simpa [hz,hc] using yes

end Joint.ModuleSupport.Delta
