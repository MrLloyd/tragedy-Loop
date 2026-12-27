import Space.CostExpand
import Calculus.Verify

open Rule Rule.Control Rule.Machine Rule.Space.Cost

#print axioms Rule.Space.Cost.machine_descent
#print axioms Rule.Space.Cost.expandCertified
#print axioms Rule.Space.Cost.expand_exact
#print axioms Rule.Space.Cost.advance_only_auto

def frame (s : String) : Frame := ⟨s,[]⟩
def jump (s : String) : Machine.Exit := .push (.unit (frame s))
def yes := E.b true
def seats0 := E.lit (.many .seq seatT [.key "席" "0"])
def menu := frame "声明"
def stopGame := Machine.Exit.endGame seats0
def repeatIt := E.eq (.var "输入") (.n 0)

def demo : Program :=
  { schema := [⟨"路",.nat,[(0,.now)],[]⟩], library := []
    nodes :=
      [{ key := "入口",point := 0,
         effect := {exits := [(yes,.push (.invoke (.unit (frame "调用")) menu (frame "中断")))]} },
       { key := "调用",point := 0,
         effect := {exits := [(yes,.ret (.eq (.field .now "路") (.n 3)))]} },
       { key := "声明",point := 0,guard := .eq (.field .now "路") (.n 0),
         offer := .select seats0 (.lit (.many .seq .nat [.n 0,.n 1])),
         effect := {exits := [(repeatIt,jump "入口"),(.un .not repeatIt,stopGame)]} },
       { key := "声明",point := 0,guard := .eq (.field .now "路") (.n 1),
         effect := {exits := [(yes,stopGame)]} },
       { key := "声明",point := 0,guard := .eq (.field .now "路") (.n 2),
         effect := {exits := [(yes,jump "中断")]} },
       { key := "中断",point := 0,effect := {exits := [(yes,stopGame)]} }] }

def start (n : Nat) : State := ⟨[("路",.n n)],.live (.run (frame "入口")) [],[]⟩
def request (x : Nat) : Label := ⟨.pick ["0"],[.n x]⟩
def verifyEq (test : Bool) (msg : String) : IO Unit :=
  unless test do throw (IO.userError msg)

def main : IO Unit := do
  IO.ofExcept (Machine.verify demo)
  let table ← IO.ofExcept (certify demo)
  verifyEq (table.lookup "声明" == some 2 && table.lookup "入口" == some 5)
    "同地址分支最大值或调用权重错误"
  let .ok paused := advance demo (start 0) | throw (IO.userError "首次补步失败")
  verifyEq (paused.labels == [automatic,automatic] && paused.state.pc == .live (.run menu) [])
    "自动越过声明"
  let inputs := List.replicate 40 (request 0) ++ [request 1]
  let .ok full := expand demo (start 0) inputs | throw (IO.userError "重试失败")
  let explicit ← IO.ofExcept (replay demo (start 0) full.labels)
  verifyEq (explicit == full.state && full.labels.length == 123 && explicitInputs full.labels == inputs &&
    outcome explicit == some ["0"]) "补步、重放或终局不一致"
  for (i,n) in [(1,3),(2,4),(3,3)] do
    let .ok r := advance demo (start i) | throw (IO.userError "自动分支失败")
    verifyEq (r.labels == List.replicate n automatic && outcome r.state == some ["0"]) "返回选择错误"
  let .error (offset,_) := expand demo (start 0) [request 9] | throw (IO.userError "错误选择通过")
  verifyEq (offset == 2) "错误步位置"
  let .error (_,_) := expand demo (start 0) [automatic] | throw (IO.userError "不应接收显式自动步")
  let extra : Node := { key := "声明",point := 0,guard := .b false,effect := {exits := [(yes,jump "入口")]} }
  let cyclic := {demo with nodes := demo.nodes ++ [extra]}
  let .error _ := certify cyclic | throw (IO.userError "隐藏循环未被检出")
  let .error _ := advance cyclic (start 0) | throw (IO.userError "未认证自动图进入补步")
  IO.println "真实单步通过，40 次声明后终局，123 步逐项重放，两条自动守卫均保留，隐藏自动环被拒绝。"
