import Calculus.Control

/-! 自动段的上界直接使用 Control 的真实工作栈类型。
    成本是供证明与审阅的自然数，不参与筛选或执行计时。 -/
namespace Rule.Space.Cost
open Rule.Control

abbrev Table := List (String × Nat)

def frameCost (t : Table) (f : Frame) := (t.lookup f.address).getD 0

def workCost (t : Table) : Work → Nat
  | .run f => frameCost t f
  | .together f fs => frameCost t f + (fs.map (frameCost t)).sum
  | .resume n c => 1 + max (frameCost t n) (frameCost t c)

def stackCost (t : Table) (ws : List Work) := (ws.map (workCost t)).sum

def blockCost (t : Table) : Block → Nat
  | .unit f => frameCost t f
  | .batch f fs => frameCost t f + (fs.map (frameCost t)).sum
  | .thenDo a b => blockCost t a + blockCost t b
  | .invoke b n c => blockCost t b + 1 + max (frameCost t n) (frameCost t c)

theorem stack_append (t : Table) (xs ys : List Work) :
    stackCost t (xs ++ ys) = stackCost t xs + stackCost t ys := by
  unfold stackCost
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

theorem block_push (t : Table) (b : Block) (tail : List Work) :
    stackCost t (b.push tail) = blockCost t b + stackCost t tail := by
  induction b generalizing tail with
  | unit f => rfl
  | batch f fs => rfl
  | thenDo a b ia ib => rw [Block.push,ia,ib,blockCost,Nat.add_assoc]
  | invoke b n c ih =>
    rw [Block.push,ih]
    simp [blockCost,stackCost,workCost,Nat.add_assoc]

/-- 表中每个地址只描述本次自动边可能压入的工作。收发玩家输入和抽取是边界。 -/
inductive Shape where
  | empty
  | push (b : Block)
  | append (a b : Shape)
  | branch (a b : Shape)
  | repeatUpTo (count : Nat) (body : Shape)
  deriving DecidableEq, Repr

def Shape.cost (t : Table) : Shape → Nat
  | .empty => 0
  | .push b => blockCost t b
  | .append a b => a.cost t + b.cost t
  | .branch a b => max (a.cost t) (b.cost t)
  | .repeatUpTo n b => n * b.cost t

def keys : Work → List String
  | .run f => [f.address]
  | .together f fs => f.address :: fs.map Frame.address
  | .resume n c => [n.address,c.address]

def Shape.refs : Shape → List String
  | .empty => []
  | .push b => (b.push []).flatMap keys
  | .append a b | .branch a b => a.refs ++ b.refs
  | .repeatUpTo _ a => a.refs

def Shape.available (t : Table) (s : Shape) := s.refs.all (fun k => (t.lookup k).isSome)

/-- 仅擦除实参，地址、同批顺序、正常和中断两条返回地址仍须逐项一致。 -/
def skeleton : Work → Work
  | .run f => .run {f with env := []}
  | .together f fs => .together {f with env := []} (fs.map fun g => {g with env := []})
  | .resume n c => .resume {n with env := []} {c with env := []}

theorem erased_cost (t : Table) (xs : List Work) :
    stackCost t (xs.map skeleton) = stackCost t xs := by
  have eq (w : Work) : workCost t (skeleton w) = workCost t w := by
    cases w <;> simp [skeleton,workCost,frameCost,Function.comp_def]
    rfl
  simp [stackCost,Function.comp_def,eq]

inductive Produces : Shape → List Work → Prop
  | empty : Produces .empty []
  | push {b xs} : xs.map skeleton = (b.push []).map skeleton → Produces (.push b) xs
  | append {a b xs ys} : Produces a xs → Produces b ys → Produces (.append a b) (xs ++ ys)
  | left {a b xs} : Produces a xs → Produces (.branch a b) xs
  | right {a b xs} : Produces b xs → Produces (.branch a b) xs
  | nil {a n} : Produces (.repeatUpTo n a) []
  | cons {a n xs ys} : Produces a xs → Produces (.repeatUpTo n a) ys →
      Produces (.repeatUpTo (n+1) a) (xs ++ ys)

theorem produced_bound (t : Table) {s : Shape} {xs : List Work} (h : Produces s xs) :
    stackCost t xs ≤ s.cost t := by
  induction h with
  | empty => exact Nat.le_refl _
  | @push b xs eq =>
    rw [← erased_cost t xs,eq,erased_cost,block_push,Shape.cost]
    simp [stackCost]
  | append _ _ ia ib =>
    rw [stack_append,Shape.cost]
    exact Nat.add_le_add ia ib
  | left _ ih => exact Nat.le_trans ih (Nat.le_max_left ..)
  | right _ ih => exact Nat.le_trans ih (Nat.le_max_right ..)
  | nil => exact Nat.zero_le _
  | cons _ _ ia ib =>
    rw [stack_append,Shape.cost,Nat.succ_mul,Nat.add_comm (_ * _)]
    exact Nat.add_le_add ia ib

abbrev Spec := List (String × Shape)

/-- 叶在表头。缺失依赖、重复定义、自环和相互依赖都会返回出错地址。 -/
def derive (t : Table) : Spec → Result Table
  | [] => .ok t
  | (k,s)::ss =>
    if (t.lookup k).isSome || !s.available t then .error k
    else derive ((k,s.cost t + 1)::t) ss

def checks (t : Table) (spec : Spec) : Bool :=
  spec.all fun (k,s) => s.available t && t.lookup k == some (s.cost t + 1)

def compile (spec : Spec) : Result Table := do
  let t ← derive [] spec
  if checks t spec then return t else throw "代价表与完整依赖不符"

theorem checked {spec : Spec} {t : Table} (h : compile spec = .ok t)
    {k : String} {s : Shape} (item : (k,s) ∈ spec) :
    s.available t ∧ t.lookup k = some (s.cost t + 1) := by
  cases e : derive [] spec with
  | error _ => simp [compile,e,Bind.bind,Except.bind] at h
  | ok c =>
    by_cases eq : checks c spec
    · simp [compile,e,eq,Bind.bind,Except.bind,Pure.pure,Except.pure] at h
      subst c
      simpa using List.all_eq_true.mp eq (k,s) item
    · simp [compile,e,eq,Bind.bind,Except.bind,MonadExceptOf.throw,Except.error] at h

end Rule.Space.Cost
