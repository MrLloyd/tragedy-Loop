import Space.CostTrigger
open Rule Rule.Control Rule.Space Rule.Space.Cost

#print axioms Rule.Space.Cost.block_push
#print axioms Rule.Space.Cost.leave_decreases
#print axioms Rule.Space.Cost.checked
#print axioms Rule.Space.Cost.triggers
#print axioms Rule.Space.Cost.due_cost
#print axioms Rule.Space.Cost.decreases
#print axioms Rule.Space.Cost.no_infinite_auto

def f (i : Nat) : Frame := ⟨toString i,[]⟩
def task : Block := .invoke (.thenDo (.unit (f 0)) (.batch (f 0) [f 0])) (f 0) (f 1)
def body : Shape := .append (.repeatUpTo 3 (.push (.unit (f 2)))) (.branch .empty (.push (.unit (f 0))))
def spec : Spec := [("0",.empty),("1",.empty),("2",.push task),("3",body)]

def verify (p : Bool) (msg : String) : IO Unit :=
  unless p do throw (IO.userError msg)

def reject (attempt : Spec) (atKey : String) : IO Unit :=
  match compile attempt with
  | .error k => verify (k == atKey) "未定位到原地址"
  | .ok _ => throw (IO.userError "错误的自动依赖图通过")

def main : IO Unit := do
  let .ok t := compile spec | throw (IO.userError "合法依赖错误")
  verify (t == [("3",20),("2",6),("1",1),("0",1)]) "未按结构推导代价"
  verify (stackCost t (task.push []) == 5 && stackCost t [.run (f 2)] == 6) "调用和返回"
  verify (workCost t (.resume (f 0) (f 2)) == 7 && workCost t (.run (f 0)) == 1)
    "两种返回代价"
  let jobs := [.run (f 2),.run (f 2),.run (f 2),.run (f 0)]
  verify (rank t [body] [] > rank t [] jobs && rank t [] jobs == 19) "外层预算"
  reject [("1",.push (.unit (f 1)))] "1"
  reject [("1",.push (.unit (f 2))),("2",.push (.unit (f 1)))] "1"
  reject [("1",.empty),("1",.empty)] "1"
  reject [("0",.empty),("2",.push task)] "2"
  let reg : Registry Nat Row := {next := 1,now := 9}
  verify ((reg.delay ⟨0,9,⟨0,[]⟩⟩).isNone && (reg.delay ⟨0,10,⟨0,[]⟩⟩).isSome)
    "同刻自排及未来任务"
  -- 选择式在声明边后进入一次自动拒绝，再回到同样的选择入口。
  let retry : Domain Nat := .rows [[0],[1]]
  let .ok rt := compile [("1",.empty),("2",.push (.unit (f 1)))]
    | throw (IO.userError "带选择边的合法重试被拒绝")
  let mut stack := [Work.run (f 1)]
  let mut records := []
  for _ in [:40] do
    verify (stack == [.run (f 1)] && retry.accepts [1]) "重试声明被删除"
    stack := [.run (f 2)]
    let returned := (Block.unit (f 1)).push []
    verify (stackCost rt returned < stackCost rt stack) "拒绝后的自动返回不降"
    records := "拒绝"::records
    stack := returned
  verify (records.length == 40 && !(checks [("1",0)] [("1",.empty)]))
    "自动图不得截断再次声明或接受无依据权重"
  IO.println "通过结构预算 1/1/6/20、阶段切换、自动环、依赖及同刻自排负测。"
