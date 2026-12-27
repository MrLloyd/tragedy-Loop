import Calculus.Check
import Space.Resource

namespace Rule.Space

/-- 资源分配的全部数值策略都由表达给定。每式是四个自然数上的闭合公式。
    未用的坐标传 0。调用方提供计划，提交过程不按规则名选择计划。 -/
structure Plan where
  available : E
  permitted : E
  transfer : E
  credit : E
  close : E
  cap : E
  deriving DecidableEq, Repr

def evaluate (e : E) (x y : Nat) (z w : Nat := 0) : Result V :=
  Rule.eval [] ⟨[],[],[],[]⟩ [("x",.n x),("y",.n y),("z",.n z),("w",.n w)] e

def number (e : E) (x y : Nat) (z w : Nat := 0) : Result Nat :=
  match evaluate e x y z w with
  | .ok (.n n) => .ok n
  | .ok _ => .error "资源式的结果必须是自然数"
  | .error err => .error err

def predicate (e : E) (x y z : Nat) : Result Bool :=
  match evaluate e x y z 0 with
  | .ok (.b b) => .ok b
  | .ok _ => .error "约束式的结果必须是布尔值"
  | .error err => .error err

def validTerm (e : E) (t : Ty) : Bool :=
  match infer [] 0 [] [("x",.nat),("y",.nat),("z",.nat),("w",.nat)] "" e with
  | .ok u => u == t
  | .error _ => false

def Plan.valid (p : Plan) : Bool :=
  validTerm p.available .nat && validTerm p.permitted .bit && validTerm p.transfer .nat &&
  validTerm p.credit .nat && validTerm p.close .nat && validTerm p.cap .nat

/-- G3 的一组数据实参。不同政策可改变表达，但相应等式需重新证明。 -/
def allocation : Plan :=
  let x := E.var "x"
  let y := E.var "y"
  let z := E.var "z"
  let w := E.var "w"
  let minXY := E.cond (.bin .le x y) x y
  let room := E.bin .sub y z
  { available := .bin .sub x y
    permitted := .bin .or (.bin .le x (.n 1)) (.bin .le y z)
    transfer := minXY
    credit := .cond (.bin .le x room) x room
    close := .bin .add (.bin .add (.bin .sub x y) z) w
    cap := minXY }

theorem allocation_available (x y : Nat) :
    number allocation.available x y = .ok (x - y) := by
  simp [allocation,number,evaluate,Rule.eval,need,List.lookup_cons,Binary.apply,Bind.bind,Except.bind]

theorem allocation_permitted (x y z : Nat) :
    predicate allocation.permitted x y z = .ok (decide (x ≤ 1 ∨ y ≤ z)) := by
  simp [allocation,predicate,evaluate,Rule.eval,need,List.lookup_cons,Binary.apply,Bind.bind,Except.bind,E.n,Pure.pure,Except.pure]

theorem allocation_transfer (x y : Nat) :
    number allocation.transfer x y = .ok (min x y) := by
  simp [allocation,number,evaluate,Rule.eval,need,List.lookup_cons,Binary.apply,Bind.bind,Except.bind]
  by_cases h : x ≤ y <;> simp [h,Nat.min_def]

theorem allocation_credit (x y z : Nat) :
    number allocation.credit x y z = .ok (min x (y-z)) := by
  simp [allocation,number,evaluate,Rule.eval,need,List.lookup_cons,Binary.apply,Bind.bind,Except.bind]
  by_cases h : x ≤ y-z <;> simp [h,Nat.min_def]

theorem allocation_close (x y z w : Nat) :
    number allocation.close x y z w = .ok (x - y + z + w) := by
  simp [allocation,number,evaluate,Rule.eval,need,List.lookup_cons,Binary.apply,Bind.bind,Except.bind]

theorem allocation_cap (x y : Nat) :
    number allocation.cap x y = .ok (min x y) := allocation_transfer x y

end Rule.Space
