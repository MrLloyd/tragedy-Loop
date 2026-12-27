import HistoryRules.MemoReads

/-! A1 的逐式代换。主写仍对同一个预写后快照求值，一次安装。
    正式的绑定、前置写、公告、控制流、发布及当前候选日志均保持不变。 -/
namespace HistoryRules
open Rule Rule.Machine

namespace MemoRead

private def before (r : Result α) (cache : Memo) (f : α → Run β) : Run β :=
  match r with
  | .error e => (.error e,cache,0)
  | .ok x => f x

private def after (r : Run α) (f : α → Result β) : Run β :=
  (r.1 >>= f,r.2)

private def next (r : Run α) (f : α → Memo → Run β) : Run β :=
  match r.1 with
  | .error e => (.error e,r.2)
  | .ok x =>
    let t := f x r.2.1
    (t.1,t.2.1,r.2.2 + t.2.2)

private theorem before_eq (r : Result α) (cache : Memo) (f : α → Run β) :
    (before r cache f).1 = (r >>= fun x => (f x).1) := by cases r <;> rfl

private theorem after_eq (r : Run α) (f : α → Result β) :
    (after r f).1 = (r.1 >>= f) := rfl

private theorem next_eq (r : Run α) (f : α → Memo → Run β) :
    (next r f).1 = (r.1 >>= fun x => (f x r.2.1).1) := by
  unfold next
  cases r.1 <;> rfl

/-- 已知成本低的字面量、普通变量等直接求值。选择只影响开销。 -/
private def useful (k : String) : E → Bool
  | .lit .. | .var .. | .field .. => false
  | .call .. => true
  | _ => ["adds","removes","moves","tokens"].contains k

private def one (k : String) (s : Snapshot) (env : Row) (e : E) (cache : Memo) : Run V :=
  if useful k e then get k s env e cache else (eval Round.program.library s env e,cache,0)

private theorem one_eq (k : String) (s : Snapshot) (env : Row) (e : E) (cache : Memo) :
    (one k s env e cache).1 = eval Round.program.library s env e := by
  unfold one
  split
  · exact get_eq k s env e cache
  · rfl

private def writes (s : Snapshot) (env : Row) : List (String × E) → Memo → Run Row
  | [],cache => (.ok [],cache,0)
  | (k,e)::xs,cache =>
    next (one k s env e cache) fun v c => after (writes s env xs c) fun vs => .ok ((k,v)::vs)

private theorem writes_eq (s : Snapshot) (env : Row) (xs : List (String × E)) (cache : Memo) :
    (writes s env xs cache).1 = (xs.mapM fun (k,e) => do
      return (k,← eval Round.program.library s env e)) := by
  induction xs generalizing cache with
  | nil => rfl
  | cons row xs ih =>
    obtain ⟨k,e⟩ := row
    rw [writes,next_eq,one_eq,List.mapM_cons]
    simp only [after_eq,ih]
    cases eval Round.program.library s env e <;> rfl

private def patch (s : State) (n : Normal) (env : Row) (cache : Memo) : Run (V × Snapshot) :=
  let p := Round.program
  let old := snapshot s
  let ev0 := eval p.library (restrict p.schema n.node.point old) env
  before (n.node.effect.pre.mapM fun (k,x) => do return (k,← ev0 x)) cache fun prep =>
  before (install p.schema n.node.point old prep) cache fun mid =>
  let view := restrict p.schema n.node.point mid
  before (eval p.library view env n.node.effect.messages) cache fun raw =>
  after (writes view env n.node.effect.patch cache) fun updates => do
    let updated ← install p.schema n.node.point mid updates
    return (raw,updated)

private theorem patch_eq (s : State) (n : Normal) (env : Row) (cache : Memo) :
    (patch s n env cache).1 = executePatch Round.program s n env := by
  simp only [patch,before_eq,after_eq,writes_eq]
  rfl

private def run (s : State) (n : Normal) (l : Label) (cache : Memo) : Run State :=
  let p := Round.program
  let snap := restrict p.schema n.node.point (snapshot s)
  before (bindValues n.binding l.values) cache fun args =>
  let env := args ++ n.env
  let ev := eval p.library snap env
  next (patch s n env cache) fun (raw,updated) m =>
    before (n.node.effect.exits.filterM fun (g,_) => do truth (← ev g)) m fun cases =>
    before (unique n.node.key cases) m fun (_,out) =>
    before (transfer p.library snap env n.tail out) m fun pc =>
    let post := restrict p.schema n.node.point updated
    let pub := Delta.publish post [("原消息",raw)] p.publish m.deltas
    after (pub.1,{m with deltas := pub.2.1},pub.2.2) fun value => do
      let ms ← messages value
      return record s l ms updated.now pc

private theorem run_eq (s : State) (n : Normal) (l : Label) (cache : Memo) :
    (run s n l cache).1 = execute Round.program s n l := by
  simp only [run,before_eq,after_eq,next_eq,patch_eq,Delta.publish_eq]
  rfl

end MemoRead

open MemoRead

def memoDispatch (s : State) (n : Normal) (l : Label) (cache : Memo) : Run State :=
  if n.accepts l then run s n l cache else (.error "非法标签",cache,0)

theorem memoDispatch_eq (s : State) (n : Normal) (l : Label) (cache : Memo) :
    (memoDispatch s n l cache).1 = dispatch Round.program s l (some n) := by
  by_cases h : n.accepts l
  · simp only [memoDispatch,dispatch,h,if_true,run_eq]
  · simp only [memoDispatch,dispatch,if_neg h]

def memoStep (s : State) (l : Label) (cache : Memo) : Result State × Memo × Nat :=
  before (normalize Round.program s) cache fun
    | none => (.error "终局无边",cache,0)
    | some n => memoDispatch s n l cache

theorem memoStep_eq (s : State) (l : Label) (cache : Memo) :
    (memoStep s l cache).1 = step Round.program s l := by
  rw [memoStep,before_eq,step]
  congr 1
  funext n
  cases n with
  | none => rfl
  | some n => exact memoDispatch_eq s n l cache

end HistoryRules
