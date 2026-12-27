import Finite.BatchTrace

/-! 置换定理用的上下文。将守卫、参数来源和并发写入的枚举顺序独立量化。
    所有声明均在证明库，程序不读取调度表。命题与实际 Machine 的定义逐一等同。-/
namespace Rule.SameBatch
open Machine Control Space

variable {α β : Type}

def gatherM (π : Schedule) (xs : List α) (f : α → Result β) :=
  (jobs f xs (π xs.length)).mapM id

theorem gatherM_exact (π : Schedule) (xs : List α) (f : α → Result β) :
    gatherM π xs f = xs.mapM f := by
  rw [gatherM,jobs_exact]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.mapM_cons,ih];rfl

def selectM (π : Schedule) (xs : List α) (f : α → Result Bool) := do
  let rows ← gatherM π xs (fun a => do return (a,← f a))
  return (rows.filter Prod.snd).map Prod.fst

private theorem select_aux (xs acc : List α) (f : α → Result Bool) :
    List.filterAuxM f xs acc = (do
      let ys ← xs.mapM (fun a => do return (a,← f a))
      return ((ys.filter Prod.snd).map Prod.fst).reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    cases e : f x with
    | error => rw [List.filterAuxM,List.mapM_cons,e];rfl
    | ok b =>
      cases b <;> rw [List.filterAuxM,List.mapM_cons,e]
      all_goals
        cases h : xs.mapM (fun a => do return (a,← f a)) <;>
          simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at h <;>
          simp [ih,h,List.filter_cons,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem selectM_exact (π : Schedule) (xs : List α) (f : α → Result Bool) :
    selectM π xs f = xs.filterM f := by
  rw [selectM,gatherM_exact,List.filterM,select_aux]
  cases xs.mapM (fun a => do return (a,← f a)) <;>
    simp [Bind.bind,Except.bind,Pure.pure,Except.pure]

structure WorkOrder where
  source : Schedule
  guard : Schedule
  pre : Schedule
  write : Schedule
  exit : Schedule
  compute : Reader
  proof : Scheduled source compute

def standard (schedule : Schedule) : WorkOrder :=
  ⟨schedule,schedule,schedule,schedule,schedule,eval,fun _ _ _ _ => .ordinary⟩

/-- 对同批开始前的选择表达、定长词及抽取直接代入调度证书。
    单次放置的组合和单射不涉及同批请求。-/
def offered (w : WorkOrder) (lib : Library) (s : Snapshot) (env : Row) (o : Offer) :
    Result (Mode × Domain V × Bindings) := do
  let run := w.compute lib s env
  match o with
  | .auto | .matchRows .. => bindOffer lib s env o
  | .draw xs =>
    let .many .seq _ vs ← run xs | throw "抽取域类型"
    return (.draw,.rows (vs.map fun a => [a]),.one)
  | .select who xs =>
    let g ← seats (← run who)
    let .many .seq _ vs ← run xs | throw "选择域类型"
    return (.pick g,.rows (vs.map fun a => [a]),.one)
  | .words who width alphabet =>
    let g ← seats (← run who)
    let .n n ← run width | throw "词长类型"
    let .many .seq t xs ← run alphabet | throw "字母表类型"
    return (.pick g,.power n xs,.all t)

theorem offered_exact (w : WorkOrder) (lib : Library) (s : Snapshot) (env : Row) (o : Offer) :
    offered w lib s env o = bindOffer lib s env o := by
  unfold offered
  rw [w.proof.exact]
  cases o <;> rfl

def decision (w : WorkOrder) (p : Program) (s : State) (f : Frame) (tail : List Work) :
    Result Normal := do
  let branches ← selectM w.guard (p.nodes.filter (·.key == f.address)) fun node => do
    truth (← w.compute p.library (restrict p.schema node.point (snapshot s)) f.env node.guard)
  let n ← Machine.unique f.address branches
  let snap := restrict p.schema n.point (snapshot s)
  let g ← seats (← w.compute p.library snap f.env n.talk)
  let (m,d,b) ← offered w p.library snap f.env n.offer
  if m == .pick [] then throw (n.key ++ " 无决策者")
  if (d.nth? 0).isNone then throw (n.key ++ " 非终局空域")
  return ⟨m,g,d,b,n,f.env,tail⟩

theorem decision_exact (w : WorkOrder) (p : Program) (s : State) (f : Frame) (tail : List Work) :
    decision w p s f tail = resolve p s f tail := by
  simp only [decision,selectM_exact,w.proof.exact,offered_exact,resolve]

def pending (w : WorkOrder) (p : Program) (s : State) :=
  match s.pc with
  | .live (.run frame) tail => (decision w p s frame tail).map some
  | _ => normalize p s

theorem pending_exact (w : WorkOrder) (p : Program) (s : State) :
    pending w p s = normalize p s := by
  unfold pending
  split <;> try rfl
  rename_i _ _ atFrame
  rw [decision_exact,normalize,atFrame]

end Rule.SameBatch
