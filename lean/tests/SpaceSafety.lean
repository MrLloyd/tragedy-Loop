import Space.SafetyExact

open Rule Rule.Machine Rule.Space.Safety

#print axioms Rule.Space.Safety.eval_total
#print axioms Rule.Space.Safety.verify_checked
#print axioms Rule.Space.Safety.reach_complete
#print axioms Rule.Space.Safety.reachable_iff
#print axioms Rule.Space.Safety.exact_event

namespace SafetyTest
def expectTrue (b : Bool) (tag : String) : IO Unit :=
  unless b do throw (IO.userError tag)

def s : State := ⟨[("值",.n 0)],.live (.run ⟨"入口",[]⟩) [],[]⟩
def seatsE (xs : List String) := E.lit (.many .seq seatT (xs.map (V.key "席")))
def numbers (xs : List Nat) := E.lit (.many .seq .nat (xs.map V.n))
def leader := seatsE ["0"]
def base : Node :=
  { key := "入口",point := 7,offer := .select leader (numbers [0,1]),
    effect := {
      pre := [("值",.var "输入")],patch := [("值",.bin .add (.field .now "值") (.n 10))],
      exits := [(.b true,.endGame leader)] } }
def program (nodes : List Node) : Program :=
  ⟨[⟨"值",.nat,[(7,.now),(7,.frozen),(7,.past)],[7]⟩],[],nodes,.var "原消息"⟩
def candidate (who : String) (k : Nat) : Label := ⟨.pick [who],[.n k]⟩
def checked (n : Node) : IO Program := do
  let p := program [n]
  IO.ofExcept (verify p)
  return p
def denied {α} (x : Result α) (tag : String) : IO Unit := do
  let .error _ := x | throw (IO.userError tag)

def run : IO Unit := do
  let p ← checked base
  let labels ← IO.ofExcept (enabled p s)
  expectTrue (labels == [candidate "0" 0,candidate "0" 1]) "初始标签"
  for (l,i) in labels.zipIdx do
    let u ← IO.ofExcept (step p s l)
    expectTrue (u.now.lookup "值" == some (.n (10+i)) && outcome u == some ["0"] &&
      u.log.length == 1 && u.log.getLast?.map Event.label == some l) "前置、赋值或重放错误"
    expectTrue ((← IO.ofExcept (enabled p u)).isEmpty) "终局有域"
    denied (step p u l) "终局有边"
  denied (step p s (candidate "1" 1)) "非法代选通过"
  denied (step p s (candidate "0" 2)) "域外选择通过"
  denied (step p s ⟨.draw,[.n 0]⟩) "混淆抽取"
  denied (verify (program [{base with effect := {base.effect with pre := [("值",.b true)]}}]))
    "错类型前置写入通过"
  denied (verify (program [{base with effect := {base.effect with exits :=
    [(.b true,.push (.unit ⟨"缺续点",[]⟩))]}}])) "缺地址通过"
  for n in [{base with offer := .select leader (numbers [])},
      {base with offer := .select (seatsE []) (numbers [0])},{base with guard := .b false}] do
    let q ← checked n
    denied (enabled q s) "空域、无控制者或缺守卫被接受"
  let duplicate := program [base,{base with effect := {base.effect with patch := []}}]
  IO.ofExcept (verify duplicate)
  denied (enabled duplicate s) "同址不同结果进入域"
  let zero := E.eq (.var "输入") (.n 0)
  let faulty : List (List (E × Machine.Exit)) := [[], [(.b true,.endGame (seatsE []))],[(.b true,.ret (.b false))],[(.b true,.pop)],
      [(.b true,.endGame leader),(.b true,.endGame (seatsE ["1"]))]]
  for out in faulty do
    let choices := (zero,Machine.Exit.endGame leader)::(out.map fun (_,dest) => (E.un .not zero,dest))
    let q ← checked {base with effect := {base.effect with exits := choices}}
    expectTrue ((← IO.ofExcept (enabled q s)) == labels) "非空域丢失"
    let _ ← IO.ofExcept (step q s (candidate "0" 0))
    denied (step q s (candidate "0" 1)) "域中错误标签有后继"
  let broken := {s with now := []}
  let needValue ← checked {base with guard := .eq (.field .now "值") (.n 0)}
  denied (enabled needValue broken) "缺失字段被跳过"
  IO.println "实机核验通过。空域、混淆模式、非法代选、同址冲突及五种有域无后继均被检出。"
end SafetyTest

def main := SafetyTest.run
