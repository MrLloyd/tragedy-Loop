import Calculus.Operations

namespace Rule

def need (msg : String) : Option α → Result α
  | some x => .ok x
  | none => .error msg

def readAt (s : Snapshot) (w : View) (f : String) : Result V := do
  match w with
  | .now => need ("缺字段 " ++ f) (s.now.lookup f)
  | .frozen => need ("缺冻结字段 " ++ f) (s.frozen.lookup f)
  | .past =>
    let t ← need ("缺历史类型 " ++ f) (s.pastTy.lookup f)
    let xs ← s.past.mapM fun r => need ("缺历史字段 " ++ f) (r.lookup f)
    return .many .seq t xs

/-- 名称解析时同时返回严格更短的依赖环境。 -/
def locate (key : String) : Library → Option (Formula × Library)
  | [] => none
  | d::ds => if d.key == key then some (d,ds) else locate key ds

theorem locate_lt {lib : Library} {k : String} {d : Formula} {ds : Library}
    (h : locate k lib = some (d,ds)) : ds.length < lib.length := by
  induction lib with
  | nil => contradiction
  | cons hd tl ih =>
    simp only [locate] at h
    split at h
    · cases h; simp
    · exact Nat.lt_succ_of_lt (ih h)

/-- 只递归到直接子式或更短的库。fold 的次数来自实际有限序列。 -/
def eval (lib : Library) (s : Snapshot) (env : Row) (e : E) : Result V := do
  match e with
  | .lit v => return v
  | .var name => need ("未绑定 " ++ name) (env.lookup name)
  | .field w f => readAt s w f
  | .un op x => op.apply (← eval lib s env x)
  | .bin op x y => op.apply (← eval lib s env x) (← eval lib s env y)
  | .cond t x y =>
    let .b yes ← eval lib s env t | throw "非布尔条件"
    if yes then eval lib s env x else eval lib s env y
  | .bind name x body =>
    let v ← eval lib s env x
    eval lib s ((name,v)::env) body
  | .fold item acc xs z body =>
    let .many .seq _ vs ← eval lib s env xs | throw "折叠需要序列"
    let a ← eval lib s env z
    vs.foldlM (fun r v => eval lib s ((item,v)::(acc,r)::env) body) a
  | .call k x =>
    let v ← eval lib s env x
    match _h : locate k lib with
    | some (d,ds) => eval ds s [(d.arg,v)] d.body
    | none => throw ("悬空或递归引用 " ++ k)
termination_by (lib.length, sizeOf e)
decreasing_by
  all_goals first | exact Prod.Lex.left _ _ (locate_lt _h) | decreasing_tactic

def Snapshot.cut (s : Snapshot) (n : Nat) : Result Snapshot :=
  if n ≤ s.past.length then .ok {s with past := s.past.take n}
  else .error "历史越界"

theorem cut_valid (s u : Snapshot) (n : Nat) (h : s.cut n = .ok u) :
    n ≤ s.past.length ∧ u.past = s.past.take n ∧ u.frozen = s.frozen ∧ u.now = s.now := by
  unfold Snapshot.cut at h
  split at h
  · cases h; simp [*]
  · contradiction

theorem no_future (s : Snapshot) (n : Nat) (h : n > s.past.length) :
    s.cut n = .error "历史越界" := if_neg (Nat.not_le_of_lt h)

end Rule
