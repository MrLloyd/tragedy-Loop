import Finite.BatchMachine

/-! 将置换推至同批参数、冻结提交、触发后缀、历史、逐席观察和结果。
    调度可以按每个提交点独立改变。输入和来源编号保持，允许多项请求相同。-/
namespace Rule.SameBatch
open Machine Control

def writeGroup (w : WorkOrder) (p : Program) (s : State) (n : Normal) (env : Row) :
    Result (V × Snapshot) := do
  let old := snapshot s
  let read := w.compute p.library (restrict p.schema n.node.point old) env
  let prep ← gatherM w.pre n.node.effect.pre fun (k,x) => do return (k,← read x)
  let mid ← install p.schema n.node.point old prep
  let issue := w.compute p.library (restrict p.schema n.node.point mid) env
  let raw ← issue n.node.effect.messages
  let writes ← gatherM w.write n.node.effect.patch fun (k,x) => do return (k,← issue x)
  let updated ← install p.schema n.node.point mid writes
  return (raw,updated)

theorem write_exact (w : WorkOrder) (p : Program) (s : State) (n : Normal) (env : Row) :
    writeGroup w p s n env = executePatch p s n env := by
  simp only [writeGroup,gatherM_exact,w.proof.exact,executePatch]

def finishGroup (w : WorkOrder) (p : Program) (s : State) (n : Normal) (l : Label) :
    Result State := do
  let snap := restrict p.schema n.node.point (snapshot s)
  let env := (← bindValues n.binding l.values) ++ n.env
  let (raw,updated) ← writeGroup w p s n env
  let chosen ← selectM w.exit n.node.effect.exits fun (g,_) => do
    truth (← w.compute p.library snap env g)
  let (_,out) ← Machine.unique n.node.key chosen
  let pc ← Machine.transfer p.library snap env n.tail out
  let post := restrict p.schema n.node.point updated
  let ms ← messages (← w.compute p.library post [("原消息",raw)] p.publish)
  return record s l ms updated.now pc

theorem finish_exact (w : WorkOrder) (p : Program) (s : State) (n : Normal) (l : Label) :
    finishGroup w p s n l = execute p s n l := by
  simp only [finishGroup,write_exact,selectM_exact,w.proof.exact,execute]

def attempt (w : WorkOrder) (p : Program) (s : State) (l : Label) : Result State := do
  let some n ← pending w p s | throw "终局无边"
  if n.accepts l then finishGroup w p s n l else throw "非法标签"

theorem attempt_exact (w : WorkOrder) (p : Program) (s : State) (l : Label) :
    attempt w p s l = step p s l := by
  simp only [attempt,pending_exact,finish_exact,step]
  cases normalize p s with
  | error => rfl
  | ok k => cases k <;> rfl

def labels (w : WorkOrder) (p : Program) (s : State) :=
  (pending w p s).map fun n => n.toList.flatMap Normal.labels

theorem choices_exact (w : WorkOrder) (p : Program) (s : State) :
    labels w p s = enabled p s := by rw [labels,pending_exact];rfl

abbrev Timeline := Nat → WorkOrder

def suffix (plan : Timeline) (p : Program) (s : State) : List Label → Result State
  | [] => .ok s
  | x::xs => (attempt (plan s.log.length) p s x).bind fun t => suffix plan p t xs

theorem suffix_exact (plan : Timeline) (p : Program) (s : State) (ls : List Label) :
    suffix plan p s ls = replay p s ls := by
  induction ls generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [suffix,replay,attempt_exact,ih]

/-- 任意输入前缀包括自动触发、非法标签和完成后的所有边。结果相等保留完整
    光标、触发任务、每条消息及座位，不经末盘等价或去重。 -/
theorem through_observation (a b : Timeline) (p : Program) (s : State) (ls : List Label)
    (seat : String) (length : Nat) :
    suffix a p s ls = suffix b p s ls ∧
    (suffix a p s ls).bind (fun u => labels (a u.log.length) p u) =
      (suffix b p s ls).bind (fun u => labels (b u.log.length) p u) ∧
    (suffix a p s ls).map State.log = (suffix b p s ls).map State.log ∧
    (suffix a p s ls).map (fun u => observe u seat length) =
      (suffix b p s ls).map (fun u => observe u seat length) ∧
    (suffix a p s ls).map outcome = (suffix b p s ls).map outcome := by
  simp only [suffix_exact,choices_exact,true_and]

end Rule.SameBatch
