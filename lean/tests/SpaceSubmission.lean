import Space.Exchange
open Rule.Space

#print axioms Rule.Space.frozen_progress
#print axioms Rule.Space.submit_iff
#print axioms Rule.Space.origin_perm
#print axioms Rule.Space.groups_bounded
#print axioms Rule.Space.debit_bound

def verify (p : Bool) (msg : String) : IO Unit :=
  unless p do throw (IO.userError msg)

def initial : Pool Nat Nat :=
  { cells := [⟨0,1,none⟩,⟨1,0,none⟩,⟨2,0,none⟩,⟨3,0,some 1⟩,⟨4,0,some 1⟩,⟨5,2,some 3⟩]
    slots := [⟨9,1,[0,1,2,3]⟩]
    limits := [⟨[3,4],1⟩] }

def check (rs : Bag Nat Nat) (expected : List Nat) (dest : Nat := 1) (p := allocation) : IO Unit := do
  let frozen : Frozen Nat Nat := ⟨7,[2,3],initial,rs⟩
  match transact p [] initial frozen with
  | .ok (used,u) =>
    verify (used == [7] && u.cells.map Cell.stock == expected && u.slots.map Slot.value == [dest])
      "资源收支、单次赋值或来源错误"
    let f2 := {frozen with requests := rs.reverse}
    let .ok v := submit p [] initial f2 | throw (IO.userError "置换后错误")
    verify (u == v) "交换来源改变结果"
  | .error e => throw (IO.userError e)

def reject (rs : Bag Nat Nat) (msg : String) (used : List Nat := [])
    (origins : List Nat := [2,3]) (b := initial) : IO Unit := do
  match submit allocation used b ⟨7,origins,initial,rs⟩ with
  | .error e => verify (e == msg) s!"首错错误 {e}"
  | .ok _ => throw (IO.userError s!"漏拒绝 {msg}")

def main : IO Unit := do
  verify allocation.valid "分配式未通过类型检查"
  check [.put 2 9 2,.put 3 9 2] [1,0,0,0,0,2] 2
  reject [.put 2 9 2,.put 3 9 3] "同键异值"
  reject [.shift 2 0 1 1,.shift 3 0 2 1] "资源约束不满足"
  reject [.inc 2 3 1,.inc 3 4 1] "共享容量冲突"
  reject [.inc 4 2 1] "请求越界"
  reject [.inc 2 6 1] "请求越界"
  reject [.put 2 9 100] "请求越界"
  reject [] "来源重复" [] [2,2]
  reject [] "冻结池已变化" [] [] {initial with limits := []}
  reject [] "提交号已使用" [7]
  check [.dec 2 0 1,.shift 3 0 1 1] [0,0,0,0,0,2]
  check [.shift 2 0 1 1,.shift 3 0 1 1] [0,1,0,0,0,2]
  check [.shift 2 0 1 3,.shift 3 1 2 1] [0,1,0,0,0,2]
  check [.inc 2 3 1,.inc 3 3 1,.inc 2 5 2] [1,0,0,1,0,3]
  check [.inc 2 1 (2^120),.inc 3 1 11] [1,2^120+11,0,0,0,2]
  let ps : List (Part Nat Nat) := [⟨2,[.put 9 3]⟩,⟨3,[.put 9 3]⟩]
  let batch := freeze initial 8 ps
  verify (batch.requests.length == 2 && batch.origins == [2,3]) "丢失相同目的地的独立来源"
  let experimental := {allocation with available := .var "x"}
  check [.dec 2 0 1,.shift 3 0 1 1] [0,1,0,0,0,2] 1 experimental
  verify (!({allocation with transfer := .b false} : Plan).valid) "无效实参"
  IO.println "通过同键同值和冲突、冻结、越权、竞争、取界、置换、通用表达替换。"
