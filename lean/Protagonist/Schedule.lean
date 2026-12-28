import Protagonist.Propagation
import Protagonist.Search

namespace Joint
open Lean Rule Machine

/-- 两条队列交替。优先队列按序读首层，另一条从 (0,0) 开始遍历
    (限度,制作地址) 的全部有限对，每遇边界进入下一条对角线。 -/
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
  let seed := q.seed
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

structure Hit where
  candidate : Json
  state : State

def checkPage (q : Query) (f : Family Json) (a : Address) : Except String (Option Hit) := do
  if a.page ≥ f.size then return none
  let some c := f.get a.page | return none
  let r := inspectCandidate {} q c (q.budget a.cap)
  if r.failed then throw "正式原始边求值失败"
  return r.hit.map (Hit.mk c)

/-- 旧命中是有初见依据的状态。新版本重建全覆盖，同时优先延伸此状态。 -/
def extendHit (q : Query) (prior : Hit) : Except String (Option Hit) := do
  let r := search {} q.target prior.state (q.budget 0)
  if r.failed then throw "续算失败"
  return r.hit.map (Hit.mk prior.candidate)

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

def cachedPage (q : Query) (f : Family Json) (a : Address) (prev : Option Memo) :
    Except String (Option Hit) × Option Memo :=
  if a.page ≥ f.size then (.ok none,prev) else
  match f.get a.page with
  | none => (.ok none,prev)
  | some c =>
    match begin? q c with
    | .error _ => (.error "正式原始边求值失败",prev)
    | .ok none => (.ok none,prev)
    | .ok (some s) =>
      let d := q.budget a.cap
      let r := reuse prev q.target s d
      let result := if r.val.failed then Except.error "正式原始边求值失败"
        else Except.ok (r.val.hit.map (Hit.mk c))
      (result, some ⟨q.target,s,d,r.val,r.property⟩)

theorem cachedPage_eq (q : Query) (f : Family Json) (a : Address) (prev : Option Memo) :
    (cachedPage q f a prev).1 = checkPage q f a := by
  by_cases h : a.page ≥ f.size
  · simp [cachedPage,checkPage,h,pure,Except.pure] <;> rfl
  cases e : f.get a.page with
  | none => simp [cachedPage,checkPage,h,e,pure,Except.pure] <;> rfl
  | some c =>
    cases init : begin? q c with
    | error _ => simp [cachedPage,checkPage,h,e,inspectCandidate,init,throw] <;> rfl
    | ok o =>
      cases o with
      | none => simp [cachedPage,checkPage,h,e,inspectCandidate,init,pure,Except.pure] <;> rfl
      | some s =>
        have inv := (reuse prev q.target s (q.budget a.cap)).property
        cases hf : (search {} q.target s (q.budget a.cap)).failed <;>
          simp [cachedPage,checkPage,h,e,inspectCandidate,init,inv,hf,pure,Except.pure,throw] <;> rfl

structure Session where
  version : Nat
  plan : Plan
  initial : Family Json
  turn : Nat := 0
  address : Address := ⟨0,0⟩
  saved : List Hit := []
  prior : List Hit := []
  keys : List String := []
  memo : Option Memo := none
  reason : Option String := none

def Session.start (q : Query) (version : Nat) (prior : List Hit) :
    Except String Session := do
  let plan ← makePlan q
  return {version,plan,initial := plan.family 0,prior}

def Session.blocked (q : Query) (version : Nat) (reason : String) : Session :=
  {version,plan := ⟨q,q.seed,[],allowAll⟩,initial := Family.ofList [],reason := some reason}

def Session.one (s : Session) : Except String (Session × Option Hit) := do
  if let h::hs := s.prior then return ({s with prior := hs}, ← extendHit s.plan.q h)
  let breadth := s.turn % 2 == 0
  let a := if breadth then Address.mk 0 (s.turn / 2) else s.address
  let f := if a.cap == 0 then s.initial else s.plan.family a.cap
  let result := cachedPage s.plan.q f a s.memo
  let hit ← result.1
  return ({s with memo := result.2,turn := s.turn+1, address := if breadth then s.address else a.next}, hit)

def Session.run (ss : Session) (work : Nat) : Except String (Session × Json) := do
  if let some reason := ss.reason then
    return (ss, Json.mkObj [("status",.str "contradiction"),("version",toJson ss.version),
      ("reason",.str reason),("results",.arr #[])])
  let mut s := ss
  let mut results := #[]
  for _ in [:work] do
    let (next,found) ← s.one
    s := next
    if let some h := found then
      let k := gameKey h.candidate
      if !s.keys.contains k then
        s := {s with saved := h :: s.saved,keys := k :: s.keys}
        results := results.push (Json.mkObj [("key",.str k),("candidate",h.candidate)])
  return (s,Json.mkObj [("version",toJson s.version),("status",.str "partial"),
    ("results",.arr results),("complete",.bool false)])

end Joint
