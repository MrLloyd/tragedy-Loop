import Model.Frames
namespace Forward

structure Core where
  loop : Nat := 1
  day : Nat := 0
  pc : Cursor := .leader
  leader : Option Hero := none
  henchman : Option String := none
  board : Board := {}
  phase : String := "开局"
  stack : List Frame := []
  limits : Limits := {}
  tasks : List Delayed := []
  used : List Nat := []
  records : List (Timing × Job) := []
  prev : Option Board := none
  letters : Option LetterOrder := none
  eligible : Seats := []
  answered : List Key := []
  demands : List String := []
  lock : Option Seats := none
  deriving Repr, DecidableEq, Inhabited

structure Entry where
  label : Label
  messages : List Message
  after : Core
  deriving Repr, DecidableEq

structure State where
  config : Config
  now : Core
  log : List Entry := []
  deriving Repr, DecidableEq

def clearBoard (c : Config) : Board :=
  {territory := c.extra.territory, meter := if ["WM","AHR","MC"].contains c.m then some 0 else none}

def initial (c : Config) : State := {config := c, now := {board := clearBoard c}}

def initializeGame (c : Config) : Except Diagnosis State := (validate c).map initial

def outcome (p : Core) : Option Seats :=
  match p.pc with
  | .finish who => some who
  | _ => none

/-- 不依赖字符串反解析。两个读取历史的指令携带实际前缀长度。 -/
def Program.inBounds (n : Nat) : Program → Prop
  | .incident (.phenomenon start _) | .friend (.finishUse start _) => start ≤ n
  | .phase (.death args) | .phase (.detach args) => args ≠ []
  | _ => True

def Frozen.inBounds (n : Nat) (f : Frozen) : Prop :=
  f.index < n ∧ (∀ j ∈ f.remaining, j.inBounds n)

def Frame.inBounds (p : Core) (n : Nat) : Frame → Prop
  | .run j => j.inBounds n
  | .submit f => f.inBounds n ∧ f.index ∉ p.used ∧ f.before = p.board
  | .tail f => f.inBounds n ∧ f.index ∈ p.used
  | .resumeAt f => f.inBounds n ∧ f.index ∈ p.used ∧ f.remaining ≠ []
  | .completed f => f.inBounds n ∧ f.index ∈ p.used ∧ f.remaining = [] ∧ f.completion ≠ []

def Core.references (p : Core) (n : Nat) : Prop :=
  p.used.Nodup ∧ (∀ i ∈ p.used, i < n) ∧ (∀ d ∈ p.tasks, d.source < n) ∧
  (∀ f ∈ p.stack, f.inBounds p n)

/-- 非轮内游标本身就是唯一的根帧，只有 finish 没有下一条指令。 -/
def Core.control (p : Core) : Prop :=
  (match p.pc with
    | .active => p.stack ≠ [] ∧ 1 ≤ p.day
    | .finish _ => p.stack = [] ∧ p.phase = "终局"
    | .answer | .judge .. | .prepare => p.stack = [] ∧ p.eligible ≠ []
    | _ => p.stack = []) ∧
  (∀ u, p.lock = some u → u ≠ [] ∧ u ⊆ heroes) ∧
  p.eligible ⊆ heroes ∧ (∀ w, outcome p = some w → w ⊆ allSeats)

def Board.keys (c : Config) (b : Board) : Prop :=
  b.dead.Nodup ∧ (b.tokens.map Prod.fst).Nodup ∧ (b.roles.map Prod.fst).Nodup ∧
  (∀ r ∈ b.roles, r.1 ∈ c.entities) ∧
  (∀ t ∈ b.tokens, t.1.2 ∈ ["友","不安","密","护","希","绝"]) ∧
  (b.ex.map Prod.fst).Nodup ∧ (∀ e ∈ b.ex, 0 < e.1 ∧ e.2 ∈ "库存" :: (c.entities ++ boards)) ∧
  (∀ z ∈ b.zones, ∃ a ∈ Tables.actions, a.key = actionKey z.1) ∧
  (∀ x ∈ b.placedAt, x.1 ∈ b.zones.map Prod.fst ∧ x.2 ⊆ c.entities ++ boards)

def Core.keys (c : Config) (p : Core) : Prop :=
  p.board.keys c ∧ (∀ v, p.prev = some v → v.safe c ∧ v.keys c) ∧
  (∀ k ∈ p.answered, k.1 ∈ c.names ∧ k.2 ∈ ["单","表","里"]) ∧ p.answered.Nodup ∧
  (∀ reason ∈ p.demands, reason ∈ ["主人公死亡","失败","立即结束","最终日完"]) ∧
  (∀ r ∈ p.records, 1 ≤ r.1.loop ∧ r.1.loop ≤ p.loop ∧ r.1.day ≤ c.days)

def Inv (s : State) : Prop :=
  s.config.Valid ∧ 1 ≤ s.now.loop ∧ s.now.loop ≤ s.config.loops ∧ s.now.day ≤ s.config.days ∧
  s.now.board.safe s.config ∧ (∀ o, s.now.letters = some o → o.letters.Perm ["A","B","C"]) ∧
  (∀ w, outcome s.now = some w → w ≠ [] ∧ (∀ u, s.now.lock = some u → u = w)) ∧
  s.now.keys s.config ∧ s.now.control ∧ s.now.references s.log.length ∧
  (∀ (i : Nat) (e : Entry), s.log[i]? = some e → e.after.references (i+1)) ∧
  (s.log.getLast?.map Entry.after).getD (initial s.config).now = s.now

end Forward

