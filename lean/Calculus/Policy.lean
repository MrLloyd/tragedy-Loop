import Calculus.Verify
namespace Rule.Machine

/-- 只有选择域可额外声明审阅根。返回的仍是原始的行，不更换后继表达或作任何状态写入。 -/
abbrev Policy := List (Nat × E)

def reviewed (p : Program) (s : State) (policy : Policy) (n : Normal) : Result Normal := do
  let some xs := policy.lookup n.node.point | return n
  let .select _ _ := n.node.offer | throw (n.node.key ++ " 非选择点")
  let snap := restrict p.schema n.node.point (snapshot s)
  let .many .seq _ labels ← eval p.library snap n.env xs | throw (n.node.key ++ " 审阅域类型")
  let rows := labels.map (fun x => [x])
  if rows.isEmpty then throw (n.node.key ++ " 审阅后无边")
  if !rows.all (fun row => n.dom.accepts row) then throw (n.node.key ++ " 增加了原域外的行")
  return {n with dom := .rows rows}

def inspectPolicy (p : Program) (policy : Policy) : Result Unit := do
  if !(policy.map Prod.fst).Nodup then throw "重复时点"
  for (pt,xs) in policy do
    let nodes := p.nodes.filter (·.point == pt)
    if nodes.isEmpty then throw "审阅根无对应时点"
    for n in nodes do
      let .select _ original := n.offer | throw (n.key ++ " 非选择点")
      expect p n [] "审阅域" xs (.many .seq (← itemTy p n original))

def effective (p : Program) (s : State) (policy : Policy) : Result (Option Normal) := do
  let some n ← normalize p s | return none
  return some (← reviewed p s policy n)

def reviewStep (p : Program) (s : State) (policy : Policy) (l : Label) : Result State := do
  let some n ← effective p s policy | throw "终局无边"
  if !n.accepts l then throw "不在有效域"
  step p s l

theorem reviewStep_iff {p s policy l t} :
    reviewStep p s policy l = .ok t ↔ step p s l = .ok t ∧
      ∃ n, effective p s policy = .ok (some n) ∧ l ∈ n.labels := by
  cases h : effective p s policy with
  | error e => simp [reviewStep,h,Bind.bind,Except.bind]
  | ok ins =>
    cases ins with
    | none => simp [reviewStep,h,Bind.bind,Except.bind,MonadExceptOf.throw,Except.error]
    | some n =>
      by_cases has : n.accepts l
      · simp [reviewStep,h,Bind.bind,Except.bind,Pure.pure,Except.pure,has,← accepts_iff]
      · simp [reviewStep,h,Bind.bind,Except.bind,Pure.pure,Except.pure,has,← accepts_iff]
end Rule.Machine

