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

structure Session where
  version : Nat
  plan : Plan
  initial : Family Json
  turn : Nat := 0
  saved : List Hit := []
  prior : List Hit := []
  reason : Option String := none
  recorded : Option Query := none

def Session.start (q : Query) (version : Nat) (prior : List Hit) :
    Except String Session := do
  let plan ← makePlan q
  return {version,plan,initial := plan.family 0,prior}

def Session.blocked (q : Query) (version : Nat) (reason : String) : Session :=
  {version,plan := ⟨q,q.seed,[],allowAll⟩,initial := Family.ofList [],reason := some reason}

def Session.address (s : Session) := diagonal (s.turn / 3)
def Session.keys (s : Session) := (s.saved.map Hit.key).eraseDups

def Session.page (s : Session) : Except String (List Hit) :=
  let q := s.plan.q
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
    | some j => examine true q j.compress (q.budget a.cap)

def Session.batch (s : Session) :=
  match s.prior with
  | [] => s.page
  | x :: _ => continueAt s.plan.q x

def Session.accept (s : Session) (xs : List Hit) : Session :=
  {s with
    prior := s.prior.drop 1
    turn := if s.prior.isEmpty then s.turn + 1 else s.turn
    saved := xs.reverse ++ s.saved}

def Session.one (s : Session) := s.batch.map s.accept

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

end Joint
