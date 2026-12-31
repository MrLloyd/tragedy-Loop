import Protagonist.EffectSupport
import Protagonist.Action
/-! 从未访原值向已收观察作确定段消元。控制和字段保留等值坐标，
    不构造标签、事件、子状态或正向执行请求。 -/
namespace Joint.Interval
open Rule Machine Control Rule.Space

structure Cut where
  snap : Snapshot
  pc : Cursor
  column : String → List Msg
  groups : List (List Nat)

def projectAt (h : Target) (s : State) : Cut :=
  ⟨snapshot s,s.pc,visible s,groupsOf h s⟩

def compatible (h : Target) (p : Cut) : Bool :=
  h.zipIdx.all fun (v,k) =>
    decide (p.column v.seat <+: v.msgs ∧ groupColumn p.groups k <+: v.counts)

def stop (h : Target) (p : Cut) : Bool :=
  h.zipIdx.all fun (v,k) =>
    decide (p.column v.seat = v.msgs ∧ groupColumn p.groups k = v.counts)

def push (h : Target) (p : Cut) (ms : List Message) (r : Row) (pc : Cursor) : Cut :=
  ⟨⟨r,r,p.snap.past ++ [r],[]⟩,pc,
    fun i => p.column i ++ (project i ms).map canon,p.groups ++ EffectSupport.receipts h ms⟩

structure Input where
  binding : Bindings
  node : Node
  env : Row
  tail : List Work

def input (n : Normal) : Input := ⟨n.binding,n.node,n.env,n.tail⟩

/-- 当前取值和下次读共享同一批前置写与修订。 -/
def changes (p : Cut) (a : Input) (env : Row) : Result (V × Snapshot) := do
  let prog := Round.program
  let i := a.node.point
  let e := a.node.effect
  let prep ← Safety.writesAt prog a.node p.snap env e.pre
  let mid ← install prog.schema i p.snap prep
  let raw ← eval prog.library (restrict prog.schema i mid) env e.messages
  let rows ← Safety.writesAt prog a.node mid env e.patch
  return (raw,← install prog.schema i mid rows)

def link (h : Target) (p : Cut) (a : Input) (vs : List V) : Result Cut := do
  let prog := Round.program
  let env := (← bindValues a.binding vs) ++ a.env
  let old := restrict prog.schema a.node.point p.snap
  let (raw,now) ← changes p a env
  let valid ← a.node.effect.exits.filterM fun (g,_) => do truth (← eval prog.library old env g)
  let (_,out) ← unique a.node.key valid
  let pc ← transfer prog.library old env a.tail out
  let post := restrict prog.schema a.node.point now
  let ms ← messages (← eval prog.library post [("原消息",raw)] prog.publish)
  return push h p ms now.now pc

/-- 只反查输入域和作用点，不读取商议显示，不造后继正规形。 -/
def demand (p : Cut) (f : Frame) (tail : List Work) : Result (Input × Domain V) := do
  let prog := Round.program
  let active ← (prog.nodes.filter (·.key == f.address)).filterM fun n => do
    truth (← eval prog.library (restrict prog.schema n.point p.snap) f.env n.guard)
  let n ← unique f.address active
  let (_,d,b) ← bindOffer prog.library (restrict prog.schema n.point p.snap) f.env n.offer
  return (⟨b,n,f.env,tail⟩,d)

def forced (d : Domain V) : Option (List V) :=
  if (d.nth? 1).isSome then none else d.nth? 0

def remainder (h : Target) (p : Cut) : Action.Horizon :=
  ⟨h.map Joint.View.seat,h.map fun v =>
    ((v.msgs.drop (p.column v.seat).length).filter Action.relevant,
      v.counts.drop p.groups.length)⟩

def original (p : Cut) (a : Input) (vs : List V) : Result (List Message) := do
  let prog := Round.program
  let env := (← bindValues a.binding vs) ++ a.env
  let prep ← Safety.writesAt prog a.node p.snap env a.node.effect.pre
  let mid ← install prog.schema a.node.point p.snap prep
  messages (← eval prog.library (restrict prog.schema a.node.point mid) env a.node.effect.messages)

/-- 反问本行发布无需先确定下一个出口。 -/
def observed (p : Cut) (a : Input) (vs : List V) : Result (List Message) := do
  let prog := Round.program
  let env := (← bindValues a.binding vs) ++ a.env
  let (raw,now) ← changes p a env
  let post := restrict prog.schema a.node.point now
  messages (← eval prog.library post [("原消息",raw)] prog.publish)

def agrees (x : Action.Horizon) (p : Cut) (a : Input) (vs : List V) :=
  match original p a vs with
  | .error _ => true
  | .ok ms => Action.agrees x ms

def matchesPost (h : Target) (p : Cut) (a : Input) (vs : List V) :=
  match observed p a vs with
  | .error _ => true
  | .ok ms => compatible h (push h p ms p.snap.now p.pc)

def consistent (h : Target) (p : Cut) (a : Input) (x : Action.Horizon) (vs : List V) :=
  agrees x p a vs && matchesPost h p a vs

/-- 原下标流式析取。card 内缺读保留未定，空区间无支持。 -/
def scan (d : Domain V) (test : List V → Bool) (i : Nat) : Nat → Bool
  | 0 => false
  | k+1 =>
    match d.nth? i with
    | none => true
    | some vs => if test vs then true else scan d test (i+1) k

def preferred (e : Cards.Support) : List V → List V → Bool
  | [], [] => true
  | a::as, b::bs => e a b && preferred e as bs
  | _, _ => false

def hint (p : Cut) (k : Nat) (v : Joint.View) : Cards.Table :=
  let rest := v.msgs.drop (p.column v.seat).length
  let panels := rest.filter (·.1 == "盘面")
  let own := match rest[1]? with
    | some ("暗置",args) => some args
    | _ => none
  ⟨v.seat,panelRows (panels.headD ("",[])).2,panels[k]?.map (panelRows ·.2),own⟩

/-- 只在当前原域按下标先试牌表建议行。无建议或建议失败仍扫同一原域。 -/
def ordered (h : Target) (p : Cut) (a : Input) (d : Domain V) (test : List V → Bool) :=
  let first := match Cards.remaining a.node.key,d with
    | some k, .cross (.choose n _) (.inject m _) =>
      let e := Cards.supports (h.map (hint p k))
      n == m && scan d (fun vs => preferred e (vs.take n) (vs.drop n) && test vs) 0 d.card
    | _,_ => false
  first || scan d test 0 d.card

/-- 本行后盘发布与出口同算。出口无法确定时只问本行的独立发布矛盾。 -/
def extend (h : Target) (p : Cut) (a : Input) (next : Cut → Bool) (vs : List V) :=
  match link h p a vs with
  | .ok q => next q
  | .error _ => matchesPost h p a vs

@[noinline] def anyChoice (h : Target) (p : Cut) (a : Input) (d : Domain V) (next : Cut → Bool) :=
  let x := remainder h p
  ordered h p a d fun vs => agrees x p a vs && extend h p a next vs

/-- 零层也检查本点，只有下一次取行需要剩余层。 -/
def ended (p : Cut) :=
  match p.pc with
  | .finish .. => true
  | _ => false

def back (h : Target) : Nat → Cut → Bool
  | 0, p => compatible h p && (stop h p || !ended p)
  | k+1, p =>
    if !compatible h p then false
    else if stop h p then true
    else match p.pc with
      | .finish .. => false
      | .live (.run f) tail =>
        match demand p f tail with
        | .ok (a,d) =>
          match forced d with
          | some vs => extend h p a (back h k) vs
          | none => anyChoice h p a d (back h k)
        | .error _ => true
      | _ => true

/-- 每段末端容许未受审阅的一条私有边。界点和非界点分别计数。
    H 只作为递归参数，计算不生成长度为 H 的表。 -/
def height (m cycles days cards extras nodes : Nat) :=
  let a := 2 * (days+1) * (cards+extras+3) * (nodes+1) + 2*cards + 3
  let b := 4 * (cycles+1) * 4 * (days+1) * (a+1)
  let j := 2 * (nodes+1) * (cards+3) + 2
  (m+1) * ((b+1) * (j+2) + 2) + m + 1

def span (h : Target) (p : Cut) : Nat :=
  let r := p.snap.now
  let count := fun k => match r.lookup k with
    | some (.n n) => n
    | _ => 0
  let size := fun k => match r.lookup k with
    | some (.many _ _ xs) => xs.length
    | _ => 0
  let m := (h.map fun v => v.msgs.length - (p.column v.seat).length).sum
  height m (count "loops") (count "days") (size "roster") (size "x") Round.program.nodes.length

/-- 首项已由本步发布因子筛过。单值与多值原域都反查尚未消费的后段。 -/
@[noinline] def keep (h : Target) (s : State) (n : Normal) (vs : List V) : Bool :=
  let p := projectAt h s
  match link h p (input n) vs with
  | .ok q => back h (span h q) q
  | .error _ => true

end Joint.Interval
