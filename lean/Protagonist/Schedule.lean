import Protagonist.StepTraversal
import Protagonist.Initialization
import Protagonist.Propagation
import Protagonist.History
import Protagonist.Writing
import Protagonist.Canonical

namespace Joint
open Lean Rule Machine

/-- 同一自然数对分别给结构页与原串页编址。 -/
structure Address where
  cap : Nat
  page : Nat
  deriving DecidableEq, Repr, Inhabited

def Address.next (a : Address) : Address :=
  if a.cap == 0 then ⟨a.page+1,0⟩ else ⟨a.cap-1,a.page+1⟩

def diagonal : Nat → Address
  | 0 => ⟨0,0⟩
  | n+1 => (diagonal n).next

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n + 1

theorem walk {n a : Nat} (atStart : diagonal n = ⟨a,0⟩) (b : Nat) (le : b ≤ a) :
    diagonal (n+b) = ⟨a-b,b⟩ := by
  induction b with
  | zero => simpa using atStart
  | succ b ih =>
    rw [← Nat.add_assoc,diagonal,ih (by omega)]
    have ne : a-b ≠ 0 := by omega
    simp [Address.next,ne,Nat.sub_sub]

theorem firstDiagonal (a : Nat) : diagonal (tri a) = ⟨a,0⟩ := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [tri,diagonal,walk ih a (by omega)]
    simp [Address.next]

theorem fair (a : Address) : diagonal (tri (a.cap+a.page) + a.page) = a := by
  rw [walk (firstDiagonal _) _ (by omega)]
  simp

def Query.budget (q : Query) (cap : Nat) :=
  cap + 4 * (q.target.map (·.msgs.length)).foldl max 0 + 16

/-- 排序只更改优先次序，所有排列仍属于地址族。 -/
def Query.rankedSeed (q : Query) : Seed :=
  let ms := q.target.head!.msgs
  let after := ms.dropWhile fun m => m != ("事件",["失踪","发生"])
  let persons := after.flatMap fun m => if m.1 == "盘面" then
    (panelRows m.2).filterMap fun row => match row with
      | "角色"::a::_ => some a
      | _ => none
    else []
  -- 初见没有公布名单。仅用正式目录的首个初区构造优先尝试，仍须 F2 校验。
  let ordinary := ["医生","职员","女学生","男学生","护士","大小姐","班长","刑警"]
  let hints := (Make.table Constants.characters).filterMap fun v => match v with
    | .pair (.key _ a) (.pair (.many _ _ (.key _ z :: _)) _) =>
      if ordinary.contains a then some (a,z) else none
    | _ => none
  let seed := if ms.isEmpty then {q.seed with board := hints} else q.seed
  { seed with board := rankedBoard persons.head? seed.board }
where
  rankedBoard (a : Option String) (xs : List (String × String)) :=
    xs.filter (some ·.1 == a) ++ xs.filter (some ·.1 != a)

structure Plan where
  q : Query
  seed : Seed
  plans : List Structure
  allowed : AllowSlot

def makePlan (q : Query) : Except String Plan := do
  let seed := q.rankedSeed
  let plans ← prepare seed
  let preferred := fun p : Structure => p.y == "FS.R3" && p.x == ["FS.R6"]
  let order := if (Support.gainsOf q).isEmpty then plans
    else plans.filter preferred ++ plans.filter (fun p => !preferred p)
  return ⟨q,seed,order,Support.restrictSlots q⟩

def Plan.family (p : Plan) (r : Nat) := assemble p.seed p.plans r p.allowed

theorem Plan.family_zero (p : Plan) (h : Make.noHermit p.seed = true) (c : Nat) :
    p.family 0 = p.family c :=
  by
    unfold Plan.family
    exact assemble_zero p.seed p.plans p.allowed true h c

/-- 只复用同一查询、同一完整机器状态及同一余深的后续问题。
    correct 为内核检查的缓存不变量，编译时擦除。 -/
structure Memo where
  h : Target
  root : State
  d : Nat
  answer : Report
  correct : answer = search {} h root d

def reuse (prev : Option Memo) (h : Target) (s : State) (d : Nat) :
    {r : Report // r = search {} h s d} :=
  match prev with
  | some e =>
    if eq : h = e.h ∧ s = e.root ∧ d = e.d then
      ⟨e.answer,by rw [eq.1,eq.2.1,eq.2.2]; exact e.correct⟩
    else ⟨_,rfl⟩
  | none => ⟨_,rfl⟩


/-- 还原用原始写法和完整日志。即使输出键相等也不合并。 -/
structure Hit where
  writing : String
  candidate : Json
  state : State

def Hit.key (x : Hit) := gameKey x.candidate
def Hit.path (x : Hit) := x.state.log.map Event.label

def checked (w : String) (j : Json) (r : Forest) : Except String (List Hit) :=
  if r.failed then .error "正式原始边求值失败"
  else .ok (r.states.map (Hit.mk w j))

def examine (fast : Bool) (q : Query) (w : String) (depth : Nat) : Except String (List Hit) :=
  match Json.parse w with
  | .error _ => .ok []
  | .ok j =>
    match begin? q j with
    | .error e => .error e
    | .ok none => .ok []
    | .ok (some s) => checked w j (forest fast q.target s depth)

def universal (q : Query) (a : Address) :=
  let b := diagonal a.cap
  examine false q (writing b.cap a.page) b.page

/-- 首层提示只加快发布，不消耗结构展开和原串地址。 -/
def suggest (q : Query) (w : String) : Except String (List Hit) :=
  match Json.parse w with
  | .error _ => .ok []
  | .ok j =>
    match begin? q j with
    | .error e => .error e
    | .ok none => .ok []
    | .ok (some s) =>
      let r := search {} q.target s (q.budget 0)
      if r.failed then .error "提示页求值失败"
      else .ok (r.hit.toList.map (Hit.mk w j))

def continueAt (q : Query) (x : Hit) :=
  checked x.writing x.candidate (forest true q.target x.state (q.budget 0))

structure Plan.Shared (p : Plan) where
  val : Family Json
  property : ∀ c, val = p.family c

def Plan.owner (p : Plan) (v : Nat) : StepReuse.Owner :=
  ⟨v,1,1,1,p.q.audience,p.q.target.map View.seat⟩

abbrev Plan.Grant (p : Plan) :=
  {allow : Bool // seatsFor p.q.audience allow = .ok (p.q.target.map View.seat)}

-- 版本只在本进程的独立计划表内编号。重开、追加和临查不查其他表。
def Plan.scope (p : Plan) (v : Nat) (g : Option p.Grant) :
    StepReuse.Scope (p.owner v) g.isSome :=
  ⟨v,v,p.q,(g.map Subtype.val).getD false,by
    cases g with
    | none => rfl
    | some a => exact a.property, rfl,rfl⟩

structure Plan.Table (p : Plan) (version : Nat) where
  entries : List (Init.Entry p.q) := []
  consumed : Nat := 0
  grant : Option p.Grant := none
  trial : StepReuse.Trial (p.scope version grant) := {base := {}}

structure Session where
  version : Nat
  plan : Plan
  initial : Family Json
  turn : Nat := 0
  saved : List Hit := []
  prior : List Hit := []
  reason : Option String := none
  recorded : Option Query := none
  shared : Option plan.Shared := none
  table : plan.Table version := {}

def Session.start (q : Query) (version : Nat) (prior : List Hit) :
    Except String Session := do
  let plan ← makePlan q
  let f := plan.family 0
  let shared : Option plan.Shared :=
    if h : Make.noHermit plan.seed then some ⟨f, plan.family_zero h⟩ else none
  return {version,plan,initial := f,prior,shared}

def Session.blocked (q : Query) (version : Nat) (reason : String) : Session :=
  {version,plan := ⟨q,q.seed,[],allowAll⟩,initial := Family.ofList [],reason := some reason,shared := none}

def Session.address (s : Session) := diagonal (s.turn / 3)
def Session.keys (s : Session) := (s.saved.map Hit.key).eraseDups

def Session.layer (s : Session) (c : Nat) : Family Json :=
  if c == 0 then s.initial else
    match s.shared with
    | some f => f.val
    | none => s.plan.family c

theorem Session.layer_eq (s : Session) (c : Nat) :
    s.layer c = if c == 0 then s.initial else s.plan.family c := by
  unfold layer
  split
  · rfl
  · cases s.shared with
    | none => rfl
    | some f => exact f.property c

def Session.page (s : Session) : Except String (List Hit) :=
  let q := s.plan.q
  let a := s.address
  if s.turn % 3 == 2 then universal q a
  else if s.turn % 3 == 0 then
    match s.initial.get (s.turn / 3) with
    | none => .ok []
    | some j => suggest q j.compress
  else
    let f := s.layer a.cap
    match f.get a.page with
    | none => .ok []
    | some j => examine true q j.compress (q.budget a.cap)

theorem Session.page_eq (s : Session) : s.page =
    (let q := s.plan.q
     let a := s.address
     if s.turn % 3 == 2 then universal q a
     else if s.turn % 3 == 0 then
       match s.initial.get (s.turn / 3) with
       | none => .ok []
       | some j => suggest q j.compress
     else
       let f := if a.cap == 0 then s.initial else s.plan.family a.cap
       match f.get a.page with
       | none => .ok []
       | some j => examine true q j.compress (q.budget a.cap)) := by
  simp only [page, layer_eq]

def Session.batch (s : Session) :=
  match s.prior with
  | [] => s.page
  | x :: _ => continueAt s.plan.q x

def Session.accept (s : Session) (xs : List Hit) : Session :=
  {s with
    prior := s.prior.drop 1
    turn := if s.prior.isEmpty then s.turn + 1 else s.turn
    saved := xs.reverse ++ s.saved}

namespace Session

inductive Source where
  | hint
  | tree (fast : Bool) (depth : Nat)

/-- turn 唯一确定该计划内的原下标。来源和深度只供本次续行使用。 -/
structure Ticket where
  turn : Nat
  source : Source
  w : String

abbrev Work (s : Session) := Except String (List Hit) × s.plan.Table s.version

open StepReuse.Traversal

abbrev Answer := Except String (List Hit)

def finishHint (w : String) (j : Json) (r : Report) : Answer :=
  if r.failed then .error "提示页求值失败"
  else .ok (r.hit.toList.map (Hit.mk w j))

def rooted (s : Session) (k : Ticket) (j : Json) (root : State) :
    Run s.table.trial (match k.source with
      | .hint => finishHint k.w j (search {} s.plan.q.target root (s.plan.q.budget 0))
      | .tree fast d => checked k.w j (forest fast s.plan.q.target root d)) := by
  cases h : k.source with
  | hint =>
    exact StepReuse.Traversal.map (fun _ => search {} s.plan.q.target root (s.plan.q.budget 0))
      (hint k.w root (s.plan.q.budget 0) s.table.trial k.turn) (finishHint k.w j)
  | tree fast d =>
    cases fast
    · exact StepReuse.Traversal.map (fun _ => forest false s.plan.q.target root d)
        (full k.w root d s.table.trial (.raw k.turn)) (checked k.w j)
    · exact StepReuse.Traversal.map (fun _ => forest true s.plan.q.target root d)
        (full k.w root d s.table.trial (.structured k.turn)) (checked k.w j)

def dispatch (s : Session) (k : Ticket)
    (r : Except String (Json × Except String (Option State))) :
    Run s.table.trial (match r with
      | .error _ | .ok (_, .ok none) => .ok []
      | .ok (_, .error e) => .error e
      | .ok (j, .ok (some root)) => match k.source with
        | .hint => finishHint k.w j (search {} s.plan.q.target root (s.plan.q.budget 0))
        | .tree fast d => checked k.w j (forest fast s.plan.q.target root d) : Answer) := by
  split
  · exact done s.table.trial (.ok [] : Answer)
  · exact done s.table.trial (.ok [] : Answer)
  · rename_i _ e; exact done s.table.trial (.error e : Answer)
  · exact rooted s k _ _

def visit (s : Session) (k : Ticket) : s.Work :=
  let (t,es) := Init.fetch k.w s.table.entries
  let r := (s.dispatch k t.val.result).val
  (r.value,{s.table with entries := es, trial := r.trial})

theorem visit_eq (s : Session) (k : Ticket) : (s.visit k).1 =
    match k.source with
    | .hint => suggest s.plan.q k.w
    | .tree fast d => examine fast s.plan.q k.w d := by
  simp only [visit, (dispatch _ _ _).property.1, Init.fetch_eq]
  cases k.source <;> simp only [suggest,examine] <;> cases Json.parse k.w with
  | error => rfl
  | ok j =>
    simp only [Except.map]
    cases begin? s.plan.q j with
    | error => rfl
    | ok o => cases o <;> rfl

def priorItem (s : Session) (x : Hit) : s.Work :=
  let r := (full x.writing x.state (s.plan.q.budget 0) s.table.trial
    (.prior s.table.consumed)).val
  (checked x.writing x.candidate r.value,
    {s.table with consumed := s.table.consumed + 1, trial := r.trial})

theorem priorItem_eq (s : Session) (x : Hit) :
    (s.priorItem x).1 = continueAt s.plan.q x :=
  congrArg (checked x.writing x.candidate) (full x.writing x.state (s.plan.q.budget 0)
    s.table.trial (.prior s.table.consumed)).property.1

def workItem (s : Session) : s.Work :=
  match s.prior with
  | x :: _ => s.priorItem x
  | [] =>
    let a := s.address
    if s.turn % 3 == 2 then
      let b := diagonal a.cap
      s.visit ⟨s.turn,.tree false b.page,writing b.cap a.page⟩
    else if s.turn % 3 == 0 then
      match s.initial.get (s.turn / 3) with
      | none => (.ok [],s.table)
      | some j => s.visit ⟨s.turn,.hint,j.compress⟩
    else
      match (s.layer a.cap).get a.page with
      | none => (.ok [],s.table)
      | some j => s.visit ⟨s.turn,.tree true (s.plan.q.budget a.cap),j.compress⟩

theorem workItem_eq (s : Session) : s.workItem.1 = s.batch := by
  simp only [workItem,batch,page,universal]
  cases s.prior with
  | cons => exact priorItem_eq ..
  | nil =>
    simp only
    (repeat' split) <;> simp only [visit_eq]

def one (s : Session) : Except String Session :=
  let (answer,table) := s.workItem
  answer.map fun xs => {s.accept xs with table}

/-- 仅在证明中分开投影。执行入口只取一次 workItem。 -/
theorem one_eq (s : Session) : s.one =
    s.batch.map (fun xs => {s.accept xs with table := s.workItem.2}) := by
  simp only [one,workItem_eq]

end Session

def Session.advance (s : Session) : Nat → Except String Session
  | 0 => .ok s
  | n+1 => s.one.bind (fun t => t.advance n)

/-- 只在答复边界投影，投影不会改变历史和工作位置。 -/
def additions (seen : List String) : List Hit → List Hit
  | [] => []
  | x::xs =>
    if seen.contains x.key then additions seen xs
    else x :: additions (x.key :: seen) xs

def Hit.wire (x : Hit) :=
  Json.mkObj [("key",.str x.key),("candidate",eraseText x.candidate)]

def Session.run (s : Session) (work : Nat) : Except String (Session × Json) := do
  if let some reason := s.reason then
    return (s,Json.mkObj [("status",.str "contradiction"),("version",toJson s.version),
      ("reason",.str reason),("results",.arr #[])])
  let t ← s.advance work
  let delta := (t.saved.take (t.saved.length - s.saved.length)).reverse
  let results := (additions s.keys delta).map Hit.wire
  return (t,Json.mkObj [("version",toJson s.version),("status",.str "partial"),
    ("results",toJson results),("complete",.bool false)])

namespace Session

/-- 仅抹去制作族共享字段。补空值后仍能执行原层计算。 -/
def forget (s : Session) : Session := {s with shared := none}

theorem page_forget (s : Session) : s.forget.page = s.page := by
  rw [page_eq, page_eq]
  rfl

theorem batch_forget (s : Session) : s.forget.batch = s.batch := by
  simp only [batch, page_forget, show s.forget.prior = s.prior from rfl,
    show s.forget.plan = s.plan from rfl]

theorem advance_forget (s : Session) (n : Nat) :
    s.forget.advance n = (s.advance n).map forget := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have cache : s.forget.workItem.2 = s.workItem.2 := by
      simp only [workItem,layer_eq,show s.forget.prior = s.prior from rfl,
        show s.forget.turn = s.turn from rfl,show s.forget.address = s.address from rfl,
        show s.forget.initial = s.initial from rfl,show s.forget.plan = s.plan from rfl]
      split <;> first | rfl | (repeat' split) <;> rfl
    simp only [advance, one_eq, batch_forget, cache]
    cases s.batch with
    | error => rfl
    | ok xs => exact ih {s.accept xs with table := s.workItem.2}

theorem run_forget (s : Session) (n : Nat) :
    s.forget.run n = (s.run n).map (fun (t,j) => (t.forget,j)) := by
  simp only [run, advance_forget, show s.forget.reason = s.reason from rfl]
  cases s.reason with
  | some => rfl
  | none => cases s.advance n <;> rfl

def strip (s : Session) : Session := {s with table := {}}

theorem one_strip (s : Session) :
    s.one.map strip = s.strip.batch.map s.strip.accept := by
  have same : s.strip.page = s.page := by
    rw [page_eq,page_eq]
    rfl
  have batchSame : s.strip.batch = s.batch := by
    simp only [batch,same,show s.strip.prior = s.prior from rfl,
      show s.strip.plan = s.plan from rfl]
  rw [one_eq,batchSame]
  cases s.batch <;> rfl

/-- 仅作归纳规格，按原 batch 和 accept 逐项计费。 -/
noncomputable def originalSteps (s : Session) : Nat → Except String Session
  | 0 => .ok s
  | n+1 => (s.batch.map s.accept).bind (fun t => t.originalSteps n)

theorem advance_strip (s : Session) (n : Nat) :
    (s.advance n).map strip = s.strip.originalSteps n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [advance,originalSteps,← one_strip]
    cases s.one with
    | error => rfl
    | ok t => exact ih t

theorem run_strip (s : Session) (work : Nat) :
    (s.run work).map (fun (t,j) => (t.strip,j)) = (do
      if let some reason := s.strip.reason then
        return (s.strip,Json.mkObj [("status",.str "contradiction"),("version",toJson s.strip.version),
          ("reason",.str reason),("results",.arr #[])])
      let t ← s.strip.originalSteps work
      let delta := (t.saved.take (t.saved.length - s.strip.saved.length)).reverse
      let results := (additions s.strip.keys delta).map Hit.wire
      return (t,Json.mkObj [("version",toJson s.strip.version),("status",.str "partial"),
        ("results",toJson results),("complete",.bool false)])) := by
  rw [run,← advance_strip,show s.strip.reason = s.reason from rfl]
  cases s.reason <;> cases s.advance work <;> rfl

end Session
end Joint
