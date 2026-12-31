import Protagonist.Input
import Protagonist.Casting

/-! FS 的第五阶段只从公开版图密的严格正差建行。每次比较都先冻结整条盘差的旧侧。
    来自其他阶段、角色转移或沉默提交的使用，仍由原始步核验，不在此重复扣。 -/

namespace Joint.Plot

abbrev Assignment := List (String × String)

structure Public where
  phase : String := "开局"
  cycle : Nat := 1
  day : Nat := 0
  live : Assignment := []
  attached : List String := []
  amounts : List (String × Nat) := []
  territory : Option String := none
  deriving Repr, DecidableEq, Inhabited

structure Gain where
  index : Nat
  prior : Public
  area : String
  value : Nat
  deriving Repr, DecidableEq, Inhabited

def Public.amount (s : Public) (z : String) := (s.amounts.lookup z).getD 0

/-- 只保留对版图来源有意义的活卡。移除区的“活”不能提供原点。 -/
def Public.write (s : Public) : List String → Public
  | ["阶段","=",k] => {s with phase := k}
  | ["轮","=",k] => {s with cycle := k.toNat?.getD s.cycle}
  | ["日","=",k] => {s with day := k.toNat?.getD s.day}
  | ["领地","=",z] => {s with territory := if Make.boards.contains z then some z else none}
  | "角色"::a::"="::vs =>
    let rest := s.live.filter (·.1 != a)
    let next := match vs with
    | [z,"活"] => if z == "远方" || Make.boards.contains z then (a,z)::rest else rest
    | _ => rest
    {s with live := next}
  | ["附着",a,"=",k] =>
    let rest := s.attached.erase a
    {s with attached := if k.toNat?.getD 0 > 0 then a::rest else rest}
  | ["实物",z,"密","=",k] =>
    if Make.boards.contains z then
      {s with amounts := (z,k.toNat?.getD 0)::(s.amounts.filter (·.1 != z))}
    else s
  | _ => s

structure Scan where
  publicState : Public := {}
  rev : List Gain := []
  deriving Repr

def Scan.push (s : Scan) (entry : Msg × Nat) : Scan :=
  let (msg,i) := entry
  if msg.1 != "盘面" then s else
  let before := s.publicState
  let after := (panelRows msg.2).foldl Public.write before
  let added := if before.phase == "5" then
    Make.boards.filterMap fun z =>
      if before.amount z < after.amount z then some (Gain.mk i before z (after.amount z))
      else none
    else []
  ⟨after,added.reverse ++ s.rev⟩

def extract (msgs : List Msg) : List Gain := (msgs.zipIdx.foldl Scan.push {}).rev.reverse

structure Context where
  gains : List Gain
  deriving Repr, DecidableEq, Inhabited

def prepare (q : Query) : Context :=
  match q.target with
  | [] => ⟨[]⟩
  | v::_ => ⟨if q.header.m == "FS" then extract v.msgs else []⟩

/-- 公开提取只依赖当前授权第一列实际收到的前缀。 -/
theorem prepare_of_exact {q : Query} {v : View} {vs : Target} {s : Rule.Machine.State}
    (cols : q.target = v :: vs) (fs : q.header.m = "FS") (hit : exactView q.target s = true) :
    (prepare q).gains = extract (visible s v.seat) := by
  have first := List.all_eq_true.mp hit (v,0) (by simp [cols,List.zipIdx])
  have same := (of_decide_eq_true first).1
  simp [prepare,cols,fs,same]

/-- owner 是原配主谋。被模仿者可为临时工，衍生卡只在运行层出现。 -/
structure Choice where
  owner : Option String
  copy : Option String
  territory : Option String
  rumour : Bool
  deriving Repr, DecidableEq

def Choice.assigned (p : Choice) (a : String) : Bool :=
  if a == "模仿犯" then p.copy.isSome && p.copy == p.owner else p.owner == some a

def Choice.agrees (p : Choice) (partialRoles : Assignment) :=
  partialRoles.all fun (a,r) => p.assigned a == (r == "主谋")

def Choice.holders (p : Choice) : List String :=
  let direct := p.owner.toList.map fun a => if a == "临时工" then "临时工？" else a
  if p.assigned "模仿犯" then "模仿犯" :: direct else direct

def owners (y : String) (names : List String) : List (Option String) :=
  if y == "FS.R2" then
    if names.contains "局外人" then [none,some "局外人"] else [none]
  else (names.filter Make.ordinary).map some

def alternatives (present : Bool) (constraint : Option String) (xs : List String) :=
  if !present then [none] else
  match constraint with
  | some a => [some a]
  | none => xs.map some

def choices (y : String) (x names : List String) (partialRoles : Assignment)
    (copy territory : Option String) : List Choice :=
  let copies := alternatives (names.contains "模仿犯") copy (names.erase "模仿犯")
  let areas := alternatives (names.contains "大人物") territory Make.boards
  (owners y names).flatMap fun a => copies.flatMap fun b => areas.filterMap fun z =>
    let p := Choice.mk a b z (x.contains "FS.R6")
    if p.agrees partialRoles then some p else none

/-- 领地随本支固定，不能从不同增量各选一种领地。UP 主也必须自己存活。 -/
def canReach (p : Choice) (g : Gain) (a : String) : Bool :=
  let s := g.prior
  match s.live.lookup a with
  | none => false
  | some home =>
    home == g.area ||
    (a == "大人物" && (s.territory.or p.territory) == some g.area) ||
    (a == "UP主" && s.attached.any fun b => s.live.lookup b == some g.area)

structure Stock where
  cycle : Nat
  day : Nat
  rumour : Bool
  available : List String
  deriving Repr, DecidableEq

def Choice.start (p : Choice) : Stock := ⟨0,0,p.rumour,p.holders⟩

def refresh (p : Choice) (g : Gain) (s : Stock) : Stock :=
  let l := g.prior.cycle
  let j := g.prior.day
  ⟨l,j,if l == s.cycle then s.rumour else p.rumour,
    if l == s.cycle && j == s.day then s.available else p.holders⟩

inductive Source where
  | rumour
  | master (card : String)
  deriving Repr, DecidableEq

structure Edge where
  index : Nat
  area : String
  before : Stock
  source : Source
  after : Stock
  deriving Repr, DecidableEq

def rows (p : Choice) (g : Gain) (s : Stock) : List Edge :=
  let r := refresh p g s
  let rule := if r.rumour then [Edge.mk g.index g.area s .rumour {r with rumour := false}] else []
  rule ++ r.available.filterMap fun a =>
    if canReach p g a then
      some (Edge.mk g.index g.area s (.master a) {r with available := r.available.erase a})
    else none

/-- 相同余量仅共用下一层运算，本层所有进入边仍保留。 -/
def distinct : List Stock → List Stock
  | [] => []
  | x::xs =>
    let tail := distinct xs
    if x ∈ tail then tail else x :: tail

structure Support where
  parents : List Stock
  edges : List Edge
  deriving Repr

def solve (p : Choice) : List Gain → List Stock → Support
  | [], states => ⟨states,[]⟩
  | g::gs, states =>
    let options := states.flatMap (rows p g)
    let tail := solve p gs (distinct (options.map Edge.after))
    let retained := options.filter fun e => decide (e.after ∈ tail.parents)
    ⟨retained.map Edge.before,retained ++ tail.edges⟩

def supports (p : Choice) (gs : List Gain) := solve p gs [p.start]

def Context.keep (c : Context) (y : String) (x names : List String) (partialRoles : Assignment)
    (copy territory : Option String := none) : Bool :=
  c.gains.isEmpty ||
    (choices y x names partialRoles copy territory).any fun p =>
      decide (p.start ∈ (supports p c.gains).parents)

end Joint.Plot
