import Protagonist.FactorJoin

/-! 只折叠已经交付的主人公盘差。每个读点同时保存旧盘、新盘及消息位置。
    一条盘差内部没有可供查询的中间位置，轮末未结或事件尚未提交时不补负证。 -/
namespace Joint.ModuleSupport

abbrev Entries := List (String × String)
abbrev Cells := List ((String × String) × Nat)

structure Panel where
  phase : String := "开局"
  cycle : Nat := 1
  day : Nat := 0
  meter : Nat := 0
  places : Entries := []
  dead : List String := []
  counters : Cells := []
  attached : List (String × Nat) := []
  territory : Option String := none
  deaths : List String := []
  contacts : List String := []
  deriving DecidableEq, Repr, Inhabited

def Panel.write (s : Panel) : List String → Panel
  | ["阶段","=",p] => {s with phase := p}
  | ["日","=",d] => {s with day := d.toNat?.getD s.day}
  | ["轮","=",d] => {s with cycle := d.toNat?.getD s.cycle}
  | ["槽","=",n] => {s with meter := n.toNat?.getD 0}
  | ["领地","=",z] => {s with territory := if Make.boards.contains z then some z else none}
  | "角色" :: a :: "=" :: args =>
    let rest := s.places.filter (·.1 != a)
    let dead := s.dead.erase a
    match args with
    | [z,status] => {s with places := (a,z)::rest, dead := if status == "死" then a::dead else dead}
    | _ => {s with places := rest,dead}
  | ["实物",a,k,"=",n] =>
    let rest := s.counters.filter (·.1 != (a,k))
    let value := n.toNat?.getD 0
    {s with counters := if value == 0 then rest else ((a,k),value)::rest}
  | ["附着",a,"=",n] =>
    let rest := s.attached.filter (·.1 != a)
    let value := n.toNat?.getD 0
    {s with attached := if value == 0 then rest else (a,value)::rest}
  | "标志" :: "死亡" :: "=" :: xs => {s with deaths := xs.filter (· != "撤下")}
  | "标志" :: "沟通" :: "=" :: xs => {s with contacts := xs.filter (· != "撤下")}
  | _ => s

def Panel.step (s : Panel) (m : Msg) : Panel :=
  if m.1 == "盘面" then (panelRows m.2).foldl Panel.write s else s

def Panel.count (s : Panel) (a k : String) := (s.counters.lookup (a,k)).getD 0
def Panel.uneasy (s : Panel) (a : String) := s.count a "不安" + s.count a "绝"
def Panel.friendly (s : Panel) (a : String) := s.count a "友" + s.count a "希"
def Panel.localPlot (s : Panel) (a : String) := s.count a "密" + s.count a "绝" - s.count a "希"
def Panel.variety (s : Panel) (a : String) := s.counters.countP (·.1.1 == a)
def Panel.physical (s : Panel) (a : String) :=
  ((s.counters.filter (·.1.1 == a)).map Prod.snd).sum
def Panel.zone (s : Panel) (a : String) := (s.places.lookup a).getD "候场"
def Panel.live (s : Panel) (a : String) :=
  !s.dead.contains a && ("远方" :: Make.boards).contains (s.zone a)
def Panel.living (s : Panel) := (s.places.map Prod.fst).filter s.live
def Panel.atZone (s : Panel) (z : String) := s.living.filter (s.zone · == z)

/-- G10 虚位不进入 LL.R2 的修正求和。 -/
def Panel.areaPlot (s : Panel) (y z : String) :=
  let cards := s.atZone z
  let base := s.count z "密"
  if y == "LL.R2" then
    base + (cards.map (s.count · "绝")).sum - (cards.map (s.count · "希")).sum
  else base

structure Read where
  index : Nat
  prior : Panel
  msg : Msg
  post : Panel
  deriving DecidableEq, Repr, Inhabited

def records (s : Panel) (i : Nat) : List Msg → List Read
  | [] => []
  | m :: ms =>
    let t := s.step m
    ⟨i,s,m,t⟩ :: records t (i+1) ms

def Read.changed (r : Read) := r.post.phase != r.prior.phase
def Read.kind (r : Read) := r.msg.1
def Read.hasDeath (r : Read) := r.post.dead.any (!r.prior.dead.contains ·)
def Read.spent (r : Read) := r.prior.counters.any fun ((a,k),n) =>
  k == "护" && r.post.count a k < n

structure Section where
  start : Read
  body : List Read
  exit : Option Read
  deriving Repr, DecidableEq

/-- 首行本身不计入其后内容。遇到下一次换阶段，连同出口单独保存。 -/
def sections (whenStart : Read → Bool) : List Read → List Section
  | [] => []
  | r :: rs =>
    let more := sections whenStart rs
    if whenStart r then
      ⟨r,rs.takeWhile (!·.changed),rs.find? Read.changed⟩ :: more
    else more

def Section.has (s : Section) (kind : String) := s.body.any (·.kind == kind)

structure Context where
  header : Header
  notifications : List Read
  events : List Section
  ends : List Section
  starts : List Section
  letters : Entries := []
  column : List Read := []
  deriving Repr, DecidableEq

def relevant (r : Read) := ["揭示","当事人","同身份","拒绝","友好声明","公开X","X","终局",
    "失败","主人公死亡"].contains r.kind ||
  (r.prior.phase == "2" && r.kind == "盘面") || r.post.meter > r.prior.meter ||
  (r.changed && r.prior.phase == "轮末")

def extract (h : Header) (msgs : List Msg) : Context :=
  let rows := records {} 0 msgs
  ⟨h,rows.filter relevant,sections (·.kind == "事件") rows,
   sections (fun r => r.changed && r.post.phase == "轮末") rows,
   sections (fun r => r.changed && r.post.phase == "轮初") rows,[],rows⟩

def bySeat (seat : String) (msgs : List Msg) : Entries :=
  msgs.filterMap fun | ("字母",[k]) => some (seat,k) | _ => none

def prepare (q : Query) : Context :=
  match q.target with
  | [] => extract q.header []
  | v :: _ =>
    let c := extract q.header (if q.header.m == "FS" then [] else v.msgs)
    {c with letters := q.target.flatMap fun u => bySeat u.seat u.msgs}

end Joint.ModuleSupport
