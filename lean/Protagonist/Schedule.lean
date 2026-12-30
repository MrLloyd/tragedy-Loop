import Protagonist.FrontierRun
import Protagonist.FrontierCut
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

def Plan.owner (p : Plan) (_v : Nat) : StepReuse.Owner :=
  ⟨0,1,1,1,p.q.audience,p.q.target.map View.seat⟩

abbrev Plan.Grant (p : Plan) :=
  {allow : Bool // seatsFor p.q.audience allow = .ok (p.q.target.map View.seat)}

-- 表在会话内独占。版本绑定票据，重开分配空表。
def Plan.scope (p : Plan) (v : Nat) (g : Option p.Grant) :
    StepReuse.Scope (p.owner v) g.isSome :=
  ⟨v,v,p.q,(g.map Subtype.val).getD false,by
    cases g with
    | none => rfl
    | some a => exact a.property, rfl,rfl⟩

structure Plan.Table (p : Plan) (version : Nat) where
  decks : List (String × Frontier.Deck) := []
  entries : List (Init.Entry p.q) := []
  consumed : Nat := 0
  grant : Option p.Grant := none
  trial : StepReuse.Trial (p.scope version grant) := {base := {}}

structure Session where
  version : Nat
  plan : Plan
  initial : Family Json
  turn : Nat := 0
  since : Nat := 0
  saved : List Hit := []
  prior : List String := []
  anchors : List (Nat × Target) := []
  routes : List (Option (Nat × Nat)) := []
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
  return {version,plan,initial := f,prior := prior.map Hit.writing,shared}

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

namespace Session

structure Ticket where
  w : String
  fast : Bool
  depth : Nat
  address : StepReuse.Address

def pick (s : Session) : Option Ticket :=
  let q := s.plan.q
  let a := s.address
  match s.prior with
  | w :: _ => some ⟨w,true,q.budget 0,⟨.prior,s.table.consumed,[]⟩⟩
  | [] =>
    if s.turn % 3 == 2 then
      let b := diagonal a.cap
      some ⟨writing b.cap a.page,false,b.page,⟨.raw,s.turn,[]⟩⟩
    else if s.turn % 3 == 0 then
      (s.initial.get (s.turn / 3)).map fun j =>
        ⟨j.compress,true,q.budget 0,⟨.hint,s.turn,[]⟩⟩
    else
      ((s.layer a.cap).get a.page).map fun j =>
        ⟨j.compress,true,q.budget a.cap,⟨.structured,s.turn,[]⟩⟩

/-- 正常命中记录其最近旧版与共同整步，顺序与 saved 一致。 -/
def accept (s : Session) (xs : List Hit) (table : s.plan.Table s.version) : Session :=
  {s with
    prior := s.prior.drop 1
    turn := if s.prior.isEmpty then s.turn + 1 else s.turn
    saved := xs.reverse ++ s.saved
    routes := xs.reverse.map (fun x => FrontierCut.choose s.anchors x.state) ++ s.routes
    table := {table with consumed := if s.prior.isEmpty then table.consumed else table.consumed + 1}}

def startDeck (ds : List (String × Frontier.Deck)) (w : String) (root : State) :=
  (ds.lookup w).getD (.seed root)

def saveDeck (ds : List (String × Frontier.Deck)) (w : String) (r : Frontier.Deck) :=
  (w,r) :: ds.filter (fun x => x.1 != w)

def finish (q : Query) (w : String) (j : Json) (r : Frontier.Deck) :=
  (r.states.filter (exactView q.target)).map (Hit.mk w j)

def visit (s : Session) (k : Ticket) : Except String Session :=
  let (t,es) := Init.fetch k.w s.table.entries
  let tab := {s.table with entries := es}
  match t.val.result with
  | .error _ | .ok (_, .ok none) => .ok (s.accept [] tab)
  | .ok (_, .error e) => .error e
  | .ok (j, .ok (some root)) =>
    let deck := startDeck tab.decks k.w root
    let r := (Frontier.runPump k.w k.address k.fast s.plan.q.target tab.trial deck k.depth).val
    if r.value.failed then .error "正式原始边求值失败"
    else .ok (s.accept (finish s.plan.q k.w j r.value)
      {tab with trial := r.trial, decks := saveDeck tab.decks k.w r.value})

def one (s : Session) : Except String Session :=
  match s.pick with
  | some k => s.visit k
  | none => .ok (s.accept [] s.table)

theorem owner_eq {s t : Session} (ext : t.plan.q.extendsOld s.plan.q = true) :
    s.plan.owner s.version = t.plan.owner t.version := by
  simp only [Query.extendsOld,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ext
  obtain ⟨⟨⟨⟨aud,_⟩,_⟩,seats⟩,_⟩ := ext
  simp only [Plan.owner,aud,seats]

/-- Owner 的等式只沿同一会话中已通过检查的追加传递。新版本不保留旧票。 -/
def inheritCells {s t : Session} (ext : t.plan.q.extendsOld s.plan.q = true) :
    StepReuse.Trial (t.plan.scope t.version t.table.grant) :=
  {base := (owner_eq ext) ▸ StepReuse.commit s.table.trial}

/-- 一个旧命中串可对应多条历史。其余原串先续已抵达某个可靠切点的叶。
    未到达或跨过全部旧点的工作仍在队列中。 -/
def resumeOrder (s : Session) : List String :=
  let anchors := (s.version,s.plan.q.target) :: s.anchors
  let pending := s.table.decks.partition fun (_,d) =>
    d.todo.any fun x => (FrontierCut.choose anchors x.state).isSome
  (s.saved.map Hit.writing ++ (pending.1 ++ pending.2).map Prod.fst).eraseDups

def inheritFrom (s t : Session) (ext : t.plan.q.extendsOld s.plan.q = true) : Session :=
  {t with
    turn := s.turn
    since := s.turn
    prior := s.resumeOrder
    anchors := (s.version,s.plan.q.target) :: s.anchors
    table := {t.table with
      entries := s.table.entries.map (Init.carry ext)
      decks := s.table.decks, trial := inheritCells ext}}

def resume (s t : Session) : Except String Session :=
  if ext : t.plan.q.extendsOld s.plan.q then .ok (inheritFrom s t ext)
  else .error "禁止跨受众或改写旧记录"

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

end Joint
