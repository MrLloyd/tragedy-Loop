import Protagonist.ModuleClockFlow

/-! 分隔符只与整串等于半角分号时冲突。值级检查以键种为参数，
    从而区分运行中的任意文本与确实用于构造盘差的公开字段。 -/
namespace Joint.ModuleSupport.Delta
open Rule

mutual
  def checks (select : String → Bool) : V → Bool
    | .key s v => !select s || (v != ";" && (s != "卡" || v != "撤下"))
    | .pair a b => checks select a && checks select b
    | .many _ _ xs => checkItems select xs
    | .just x => checks select x
    | _ => true
  def checkItems (select : String → Bool) : List V → Bool
    | [] => true
    | x::xs => checks select x && checkItems select xs
end

@[simp] theorem check_items (select xs) :
    checkItems select xs = xs.all (checks select) := by
  induction xs <;> simp_all [checkItems]

@[simp] theorem checks_many (select k t xs) :
    checks select (.many k t xs) = xs.all (checks select) := by
  rw [checks,check_items]

def keySort (s : String) := s != "文本"

def publicKeys := ["loop","day","phase","leader","territory","meter","m","loc","settledLoc",
  "dead","tokens","zones","attached","blocked","死亡","沟通"]

def Protected (r : Row) : Prop :=
  ∀ k ∈ publicKeys, ∀ v, r.lookup k = some v → checks (fun _ => true) v = true

end Joint.ModuleSupport.Delta
