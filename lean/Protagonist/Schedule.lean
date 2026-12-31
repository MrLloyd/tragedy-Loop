import Protagonist.FrontierRun
import Protagonist.FrontierCut
import Protagonist.Initialization
import Protagonist.RawSupport
import Protagonist.Propagation
import Protagonist.History
import Protagonist.Writing
import Protagonist.Canonical
import Protagonist.CastStage
import Protagonist.ModuleSupport
import Protagonist.Receipt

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
  first : CastStage.Pool seed plans allowed 0 := CastStage.pool seed plans allowed 0

def makePlan (q : Query) : Except String Plan := do
  let seed := q.rankedSeed
  let plans ← prepare seed
  let preferred := fun p : Structure => p.y == "FS.R3" && p.x == ["FS.R6"]
  let order := if (Support.gainsOf q).isEmpty then plans
    else plans.filter preferred ++ plans.filter (fun p => !preferred p)
  return { q,seed,plans := order,allowed := Support.restrictSlots q }

def Plan.panels (p : Plan) (r : Nat) :=
  if r == 0 then p.first.items else CastStage.panels p.seed p.plans p.allowed r

def Plan.family (p : Plan) (r : Nat) := CastStage.original (p.panels r)

theorem Plan.family_eq (p : Plan) (r : Nat) :
    p.family r = assemble p.seed p.plans r p.allowed := by
  unfold family panels
  split
  · rename_i e
    rw [p.first.correct,CastStage.original_eq,beq_iff_eq.mp e]
  · exact CastStage.original_eq ..

theorem Plan.family_zero (p : Plan) (h : Make.noHermit p.seed = true) (c : Nat) :
    p.family 0 = p.family c :=
  by
    rw [Plan.family_eq,Plan.family_eq]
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

/-- 只冻结原位的解码资料。新目标和授权从当前会话取，不能借此恢复旧票。 -/
structure Origin where
  version : Nat
  plan : Plan
  initial : Family Json
  shared : Option plan.Shared

structure Recheck where
  origin : Origin
  turn : Nat

/-- 原解码位置须一直可取。暂缓理由只属持有它的表的版本和目标。 -/
structure Deferred where
  page : Recheck
  reason : String

structure Plan.Table (p : Plan) (version : Nat) where
  decks : List (String × Frontier.Deck) := []
  entries : List (Init.Entry p.q) := []
  rejected : List (RawSupport.Rejected p.q) := []
  consumed : Nat := 0
  deferred : List Deferred := []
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
  recovery : List Recheck := []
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
  {version,plan := {q,seed := q.seed,plans := [],allowed := allowAll},initial := Family.ofList [],reason := some reason,shared := none}

def Session.address (s : Session) := diagonal (s.turn / 3)
def Session.keys (s : Session) := (s.saved.map Hit.key).eraseDups

def Session.origin (s : Session) : Origin := ⟨s.version,s.plan,s.initial,s.shared⟩

def Origin.layer (s : Origin) (c : Nat) : Family Json :=
  if c == 0 then s.initial else
    match s.shared with
    | some f => f.val
    | none => s.plan.family c

def Session.layer (s : Session) (c : Nat) := s.origin.layer c

theorem Session.layer_eq (s : Session) (c : Nat) :
    s.layer c = if c == 0 then s.initial else s.plan.family c := by
  simp only [layer,origin,Origin.layer]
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

/-- 每份票据对应一次扣账，原有的优先串后接未完复核及新版原位。 -/
def backlog (s : Session) := s.prior.length + s.recovery.length
def ordinary (s : Session) := s.prior.isEmpty && s.recovery.isEmpty

def recheckAddress (page : Recheck) (i : Nat) : StepReuse.Address :=
  ⟨.prior,i,[⟨"原位复核",page.turn,page.origin.version,page.turn % 3⟩]⟩

def originalAddress (n : Nat) : StepReuse.Address :=
  ⟨if n % 3 == 2 then .raw else if n % 3 == 0 then .hint else .structured,n,[]⟩

def observations (q : Query) : CastStage.Observe :=
  let fs := Plot.prepare q
  let modules := ModuleSupport.prepare q
  fun p names given days ex =>
    modules.keep p.y p.x names given days ex (some p) &&
    fs.keep p.y p.x names (CastStage.fronts given)
      (ex.bind (CastStage.parameter · "copy")) (ex.bind (CastStage.parameter · "territory"))

/-- 外层空是原位置本来无值，内层空要求换目标后按原位重查。 -/
def selectCandidate (q : Query) (o : Origin) (cap index : Nat) : Option (Option Json) :=
  let c := if o.shared.isSome then 0 else cap
  CastStage.select (fun g i => Receipt.keep q.target &&
    CastStage.keep o.plan.seed c (observations q) (FirstSupport.keep q) g i)
    (o.plan.panels c) index

inductive Selection where
  | ticket (k : Ticket)
  | empty
  | defer (item : Deferred)

def candidate (q : Query) (page : Recheck) (atPos : StepReuse.Address)
    (cap index : Nat) : Selection :=
  match selectCandidate q page.origin cap index with
  | none => .empty
  | some none => .defer ⟨page,"制作支在当前观察下无支持"⟩
  | some (some j) => .ticket ⟨j.compress,true,q.budget cap,atPos⟩

/-- 按来源的原始基数解码。预算取新目标，原串页保持完整模式与原深度。 -/
def pickSlot (q : Query) (page : Recheck) (atPos : StepReuse.Address) : Selection :=
  let a := diagonal (page.turn / 3)
  if page.turn % 3 == 2 then
    let b := diagonal a.cap
    .ticket ⟨writing b.cap a.page,false,b.page,atPos⟩
  else if page.turn % 3 == 0 then
    candidate q page atPos 0 (page.turn / 3)
  else
    candidate q page atPos a.cap a.page

def pick (s : Session) : Selection :=
  match s.prior with
  | w :: _ => .ticket ⟨w,true,s.plan.q.budget 0,⟨.prior,s.table.consumed,[]⟩⟩
  | [] =>
    match s.recovery with
    | page :: _ => pickSlot s.plan.q page (recheckAddress page s.table.consumed)
    | [] => pickSlot s.plan.q ⟨s.origin,s.turn⟩ (originalAddress s.turn)

/-- 正常命中记录其最近旧版与共同整步，顺序与 saved 一致。 -/
def accept (s : Session) (xs : List Hit) (table : s.plan.Table s.version) : Session :=
  {s with
    prior := s.prior.drop 1
    recovery := if s.prior.isEmpty then s.recovery.drop 1 else s.recovery
    turn := if s.ordinary then s.turn + 1 else s.turn
    saved := xs.reverse ++ s.saved
    routes := xs.reverse.map (fun x => FrontierCut.choose s.anchors x.state) ++ s.routes
    table := {table with consumed := if s.ordinary then s.table.consumed else s.table.consumed + 1}}

theorem accept_clock (s : Session) (xs : List Hit) (tab : s.plan.Table s.version) :
    s.turn + 1 + (s.accept xs tab).backlog = (s.accept xs tab).turn + s.backlog := by
  cases p : s.prior <;> cases r : s.recovery <;>
    simp [backlog,accept,ordinary,p,r] <;> omega

def startDeck (ds : List (String × Frontier.Deck)) (w : String) (root : State) :=
  (ds.lookup w).getD (.seed root)

def saveDeck (ds : List (String × Frontier.Deck)) (w : String) (r : Frontier.Deck) :=
  (w,r) :: ds.filter (fun x => x.1 != w)

def finish (q : Query) (w : String) (j : Json) (r : Frontier.Deck) :=
  (r.ordered.filter (exactView q.target)).map (Hit.mk w j)

def ruledOut (s : Session) (w : String) :=
  s.table.rejected.any fun x => x.val == w

abbrev RootChoice (s : Session) (k : Ticket) :=
  List (RawSupport.Rejected s.plan.q) ⊕ ({t // t = Init.compute s.plan.q k.w} × List (Init.Entry s.plan.q))

/-- 只有原串完整位置在首次传输成功后尝试提前拒绝。
    证书只涉及原串及授权席与公开初见。跨版本须以 extendsOld 证明列与初见不变。 -/
def rootChoice (s : Session) (k : Ticket) : RootChoice s k :=
  if s.ruledOut k.w then .inl s.table.rejected else
  match h : Init.screenedFetch k.w s.table.entries (fun raw => !k.fast && RawSupport.reject s.plan.q raw) with
  | none =>
    .inl (⟨k.w,by
      rw [Init.screenedFetch_eq] at h
      split at h
      · rename_i skip
        simp only [Bool.and_eq_true] at skip
        exact skip.2.2
      · contradiction⟩ :: s.table.rejected)
  | some hit => .inr hit

theorem rootChoice_spec (s : Session) (k : Ticket) :
    (∃ ds, s.rootChoice k = .inl ds ∧ RawSupport.reject s.plan.q (Init.readFields (Json.parse k.w)) = true ∧
      s.table.rejected ⊆ ds ∧ ∀ w, ds.any (fun x => x.val == w) = (k.w == w || s.ruledOut w)) ∨
    s.rootChoice k = .inr (Init.fetch k.w s.table.entries) := by
  unfold rootChoice
  split
  · rename_i old
    refine .inl ⟨_,rfl,?_,List.Subset.refl _,?_⟩
    · obtain ⟨x,_,eq⟩ := List.any_eq_true.mp old
      rw [← beq_iff_eq.mp eq]
      exact x.property
    · intro w
      change s.ruledOut w = _
      by_cases eq : k.w = w
      · subst w; simp [old]
      · simp [eq]
  · split
    · rename_i h
      refine .inl ⟨_,rfl,?_,List.subset_cons_of_subset _ (List.Subset.refl _),fun w => rfl⟩
      rw [Init.screenedFetch_eq] at h
      split at h
      · rename_i skip
        simp only [Bool.and_eq_true] at skip
        exact skip.2.2
      · contradiction
    · rename_i hit h
      rw [Init.screenedFetch_eq] at h
      split at h
      · contradiction
      · cases h
        exact .inr rfl

def visit (s : Session) (k : Ticket) : Except String Session :=
  match s.rootChoice k with
  | .inl ds => .ok (s.accept [] {s.table with rejected := ds})
  | .inr (t,es) =>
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
  | .ticket k => s.visit k
  | .empty => .ok (s.accept [] s.table)
  | .defer item => .ok (s.accept [] {s.table with deferred := item :: s.table.deferred})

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

/-- 暂缓项与仍未访问的复核尾各出现一次。只携原位，不沿用旧结论。 -/
def outstanding (s : Session) : List Recheck :=
  (s.table.deferred.reverse.map Deferred.page ++ s.recovery).mergeSort fun a b =>
    if a.origin.version == b.origin.version then a.turn ≤ b.turn
    else a.origin.version < b.origin.version

def recoverOrder (s t : Session) : List Recheck :=
  let src := t.origin
  s.outstanding ++ (List.range s.turn).map (Recheck.mk src)

def inheritFrom (s t : Session) (ext : t.plan.q.extendsOld s.plan.q = true) : Session :=
  {t with
    turn := s.turn
    since := s.turn
    prior := s.resumeOrder
    recovery := s.recoverOrder t
    anchors := (s.version,s.plan.q.target) :: s.anchors
    table := {t.table with
      consumed := 0
      deferred := []
      entries := s.table.entries.map (Init.carry ext)
      rejected := s.table.rejected.map (RawSupport.carry ext)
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
