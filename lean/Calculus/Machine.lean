import Calculus.Control
import Calculus.Projection

namespace Rule.Machine
open Control Space

abbrev Seats := List String
def textT := Ty.key "文本"
def seatT := Ty.key "席"
def groupT := Ty.many .seq seatT
def msgT := Ty.pair groupT (.pair textT (.many .seq textT))
def outputT := Ty.many .seq msgT

structure Message where
  audience : Seats
  kind : String
  args : List String
  deriving Repr, DecidableEq, Lean.ToJson

inductive Mode where
  | auto | pick (group : Seats) | draw
  deriving Repr, DecidableEq

structure Label where
  mode : Mode
  values : List V
  deriving Repr, DecidableEq

structure Event where
  label : Label
  messages : List Message
  after : Row
  next : Cursor
  deriving Repr, DecidableEq

structure State where
  now : Row
  pc : Cursor
  log : List Event := []
  deriving Repr, DecidableEq

def outcome (s : State) : Option Seats :=
  match s.pc with
  | .finish w ws => some (w::ws)
  | _ => none

def project (seat : String) (ms : List Message) : List (String × List String) :=
  (ms.filter (fun m => m.audience.contains seat)).map fun m => (m.kind,m.args)

def observe (s : State) (seat : String) (n : Nat) : Option (List (String × List String)) :=
  if n ≤ s.log.length then some ((s.log.take n).flatMap fun v => project seat v.messages) else none

def record (s : State) (l : Label) (ms : List Message) (r : Row) (pc : Cursor) : State :=
  ⟨r,pc,s.log ++ [⟨l,ms,r,pc⟩]⟩

def snapshot (s : State) : Snapshot := ⟨s.now,s.now,s.log.map Event.after,[]⟩

/-- 输入域先用值表达求出各因子，行索引保持因子结构。 -/
inductive Offer where
  | auto
  | select (who values : E)
  | draw (values : E)
  | matchRows (who width left right : E)
  | words (who width alphabet : E)
  deriving Repr, DecidableEq

inductive Exit where
  | push (code : Block)
  | pop
  | ret (cut : E)
  | endGame (winners : E)
  deriving Repr, DecidableEq

structure Effect where
  patch : List (String × E) := []
  messages : E := .empty .seq msgT
  exits : List (E × Exit)
  pre : List (String × E) := []
  deriving Repr, DecidableEq

structure Node where
  key : String
  point : Nat
  guard : E := .b true
  talk : E := .empty .seq seatT
  wire : String := ""
  offer : Offer := .auto
  effect : Effect
  deriving Repr, DecidableEq

structure Program where
  schema : Schema
  library : Library
  nodes : List Node
  publish : E := .var "原消息"

inductive Bindings where
  | none
  | one
  | separate (n : Nat) (a b : Ty)
  | all (t : Ty)
  deriving Repr, DecidableEq

def bindValues (binding : Bindings) (row : List V) : Result Row :=
  match binding,row with
  | .none,[] => .ok []
  | .one,[x] => .ok [("输入",x)]
  | .separate n a b,xs =>
    .ok [("左列",.many .seq a (xs.take n)),("右列",.many .seq b (xs.drop n))]
  | .all t,xs => .ok [("输入",.many .seq t xs)]
  | _,_ => .error "输入形状"

structure Normal where
  mode : Mode
  discussion : Seats
  dom : Domain V
  binding : Bindings
  node : Node
  env : Row
  tail : List Work
  deriving Repr, DecidableEq

def keys (sort : String) : V → Result (List String)
  | .many .seq (.key s) xs => do
    if sort != s then throw ("键类型 " ++ sort)
    xs.mapM fun v => match v with
      | .key t k => if t == sort then .ok k else .error "键类别"
      | _ => .error "键值"
  | _ => .error ("非序列 " ++ sort)

def seats := keys "席"

def messages : V → Result (List Message)
  | .many .seq _ xs => xs.mapM fun x => do
    let .pair who (.pair (.key "文本" name) args) := x | throw "消息类型"
    return ⟨← seats who,name,← keys "文本" args⟩
  | _ => .error "消息序列"

def truth : V → Result Bool
  | .b x => .ok x
  | _ => .error "非布尔守卫"

def bindOffer (lib : Library) (s : Snapshot) (env : Row) (o : Offer) :
    Result (Mode × Domain V × Bindings) := do
  let ev := eval lib s env
  match o with
  | .auto => return (.auto, .rows [[]],.none)
  | .draw xs =>
    let .many .seq _ vs ← ev xs | throw "抽取域类型"
    return (.draw,.rows (vs.map fun v => [v]),.one)
  | .select who xs =>
    let g ← seats (← ev who)
    let .many .seq _ vs ← ev xs | throw "选择域类型"
    return (.pick g,.rows (vs.map fun v => [v]),.one)
  | .words who width alphabet =>
    let g ← seats (← ev who)
    let .n n ← ev width | throw "词长类型"
    let .many .seq t xs ← ev alphabet | throw "字母表类型"
    return (.pick g,.power n xs,.all t)
  | .matchRows who width left right =>
    let g ← seats (← ev who)
    let .n n ← ev width | throw "配对数类型"
    let .many .seq a xs ← ev left | throw "左因子类型"
    let .many .seq b ys ← ev right | throw "右因子类型"
    return (.pick g,.cross (.choose n xs) (.inject n ys),.separate n a b)

def unique (key : String) : List α → Result α
  | [x] => .ok x
  | [] => .error (key ++ " 无适用分支")
  | _ => .error (key ++ " 同时命中互斥分支")

def resolve (p : Program) (s : State) (f : Frame) (tail : List Work) : Result Normal := do
  let branches ← (p.nodes.filter (·.key == f.address)).filterM fun node => do
    truth (← eval p.library (restrict p.schema node.point (snapshot s)) f.env node.guard)
  let n ← unique f.address branches
  let snap := restrict p.schema n.point (snapshot s)
  let g ← seats (← eval p.library snap f.env n.talk)
  let (m,d,b) ← bindOffer p.library snap f.env n.offer
  if m == .pick [] then throw (n.key ++ " 无决策者")
  if (d.nth? 0).isNone then throw (n.key ++ " 非终局空域")
  return ⟨m,g,d,b,n,f.env,tail⟩

def normalize (p : Program) (s : State) : Result (Option Normal) :=
  match s.pc with
  | .finish .. => .ok none
  | .live (.run f) tail => (resolve p s f tail).map some
  | .live (.resume ..) _ => .error "调用未返回"
  | .live (.together ..) _ => .error "同步收集需要冻结池"

def transfer (lib : Library) (s : Snapshot) (env : Row) (tail : List Work) :
    Exit → Result Cursor
  | .push b => enter (b.push tail)
  | .pop => enter tail
  | .ret t => do leave (← truth (← eval lib s env t)) tail
  | .endGame w => do finish (← seats (← eval lib s env w))

def executePatch (p : Program) (s : State) (n : Normal) (env : Row) : Result (V × Snapshot) := do
  let old := snapshot s
  let ev0 := eval p.library (restrict p.schema n.node.point old) env
  let prep ← n.node.effect.pre.mapM fun (k,x) => do return (k,← ev0 x)
  let mid ← install p.schema n.node.point old prep
  let ev := eval p.library (restrict p.schema n.node.point mid) env
  let raw ← ev n.node.effect.messages
  let updates ← n.node.effect.patch.mapM fun (k,x) => do return (k,← ev x)
  let updated ← install p.schema n.node.point mid updates
  return (raw,updated)

def execute (p : Program) (s : State) (n : Normal) (l : Label) : Result State := do
  let snap := restrict p.schema n.node.point (snapshot s)
  let env := (← bindValues n.binding l.values) ++ n.env
  let ev := eval p.library snap env
  let (raw,updated) ← executePatch p s n env
  let cases ← n.node.effect.exits.filterM fun (g,_) => do truth (← ev g)
  let (_,out) ← unique n.node.key cases
  let pc ← transfer p.library snap env n.tail out
  let post := restrict p.schema n.node.point updated
  let ms ← messages (← eval p.library post [("原消息",raw)] p.publish)
  return record s l ms updated.now pc

def Normal.accepts (n : Normal) (l : Label) : Bool :=
  l.mode == n.mode && n.dom.accepts l.values

def Normal.labels (n : Normal) := n.dom.enumerate.map (Label.mk n.mode)
def Normal.page (n : Normal) (off count : Nat) := (n.dom.page off count).map (Label.mk n.mode)

def enabled (p : Program) (s : State) : Result (List Label) :=
  (normalize p s).map fun n => n.toList.flatMap Normal.labels

def dispatch (p : Program) (s : State) (l : Label) : Option Normal → Result State
  | none => .error "终局无边"
  | some n => if n.accepts l then execute p s n l else .error "非法标签"

def step (p : Program) (s : State) (l : Label) : Result State :=
  (normalize p s).bind (dispatch p s l)

def replay (p : Program) (s : State) : List Label → Result State
  | [] => .ok s
  | l::ls => (step p s l).bind fun t => replay p t ls

inductive Reach (p : Program) (start : State) : State → Prop
  | initial : Reach p start start
  | extend {s t l} : Reach p start s → step p s l = .ok t → Reach p start t
end Rule.Machine
