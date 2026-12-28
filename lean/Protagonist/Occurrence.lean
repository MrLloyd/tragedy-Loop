import Protagonist.Observation

/-! G8 以实际 301 后盘为登记。下列限度域只适用已固定其他条件的单卡阈值分支。 -/
namespace Joint.Occurrence
open Rule Machine

structure Instance where
  loop : Nat
  day : Nat
  serial : Nat
  key : String
  title : String
  actors : List String
  zone : String
  hit : Bool
  first : Bool
  total : Nat
  inLoop : Nat
  deriving Repr, Lean.ToJson

private def number (r : Row) (k : String) : Option Nat := do
  let .n n ← r.lookup k | none
  return n

private def bit (r : Row) (k : String) : Option Bool := do
  let .b b ← r.lookup k | none
  return b

private def name (r : Row) (k sort : String) : Option String := do
  let .key tag x ← r.lookup k | none
  guard (tag == sort)
  return x

private def countDay (r : Row) (k : String) (d : Nat) : Option Nat := do
  let .many .seq .nat days ← r.lookup k | none
  return days.count (.n d)

/-- 诊断用。调用方传入原始执行节点和同一条成功边的后盘。
空日、AI 调用、其他未判定位置均无实例，不读旧盘残留的判定位。 -/
def instantiated (n : Normal) (t : State) : Option Instance := do
  guard (n.node.point == 301)
  let r := t.now
  let loop ← number r "loop"
  let day ← number r "day"
  let serial ← number r "eventSerial"
  let key ← name r "eventKey" "事件"
  let title ← name r "eventTitle" "文本"
  let .many .seq _ cards ← t.now.lookup "eventActors" | none
  let actors ← cards.mapM fun
    | .key "卡" actor => some actor
    | _ => none
  let zone ← name r "actorZone" "区域"
  let hit ← bit r "eventReal"
  let first ← bit r "firstHit"
  return ⟨loop,day,serial,key,title,actors,zone,hit,first,← countDay r "occurred" day,
    ← countDay r "inLoop" day⟩

structure Interval where
  lo : Nat
  hi : Option Nat
  deriving Repr, DecidableEq

def Interval.holds (r : Interval) (x : Nat) : Prop :=
  r.lo ≤ x ∧ ∀ y ∈ r.hi, x ≤ y

def Interval.inter (p q : Interval) : Interval :=
  ⟨max p.lo q.lo, match p.hi, q.hi with
    | some a, some b => some (min a b)
    | some a, _ => some a
    | _, y => y⟩

theorem inter_iff (p q : Interval) (x : Nat) :
    (p.inter q).holds x ↔ p.holds x ∧ q.holds x := by
  rcases p with ⟨u,_|a⟩ <;> rcases q with ⟨v,_|b⟩ <;>
    simp [Interval.inter, Interval.holds, Option.mem_def] <;> omega

abbrev Domain := List Interval

def admits (d : Domain) (x : Nat) : Prop := ∃ r ∈ d, r.holds x

def together (p q : Domain) : Domain := p.flatMap fun a => q.map a.inter

theorem together_iff (p q : Domain) (x : Nat) :
    admits (together p q) x ↔ admits p x ∧ admits q x := by
  constructor
  · rintro ⟨r,m,h⟩
    obtain ⟨a,ma,u⟩ := List.mem_flatMap.mp m
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp u
    exact ⟨⟨a,ma,(inter_iff a b x).mp h |>.1⟩,⟨b,mb,(inter_iff a b x).mp h |>.2⟩⟩
  · rintro ⟨⟨a,ma,u⟩,⟨b,mb,v⟩⟩
    exact ⟨a.inter b, List.mem_flatMap.mpr ⟨a,ma,List.mem_map.mpr ⟨b,mb,rfl⟩⟩,
      (inter_iff a b x).mpr ⟨u,v⟩⟩

theorem alternatives_iff (p q : Domain) (x : Nat) :
    admits (p ++ q) x ↔ admits p x ∨ admits q x := by
  simp [admits,or_and_right, exists_or]

def limit (hit : Bool) (b score : Nat) : Domain :=
  if hit then
    if b ≤ score then [⟨0,some (score-b)⟩] else []
  else
    [⟨if b ≤ score then score-b+1 else 0, none⟩]

theorem limit_iff (hit : Bool) (b score x : Nat) :
    admits (limit hit b score) x ↔ hit = decide (x + b ≤ score) := by
  cases hit <;> by_cases h : b ≤ score <;>
    simp [limit,admits,Interval.holds,h,Option.mem_def] <;> omega

def contains (d : Domain) (x : Nat) : Bool :=
  d.any fun p => decide (p.lo ≤ x) && p.hi.all fun hi => decide (x ≤ hi)

theorem contains_iff (d : Domain) (x : Nat) : contains d x = true ↔ admits d x := by
  simp only [contains,List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,admits]
  apply exists_congr
  intro p
  cases p with
  | mk lo hi => cases hi <;> simp [Interval.holds, Option.mem_def]

def limitOf (s : State) : Option Nat := do
  let .just (.n x) ← s.now.lookup "extra.limit" | none
  return x

/-- 只在 301 的真实判定前盘取值。保留侦探选区标签，未决时返回 none。
    使用正式 reaches 的两个子式，修正限度为 X+b，得分已包含全部修正。 -/
def constraint (s : State) (l : Label) (want : Bool) : Option Domain := do
  let x ← limitOf s
  let read := fun expr => (eval Round.program.library
    (restrict Round.program.schema 301 (snapshot s)) [] expr).toOption
  let a := Casting.card "仙人"
  let detective ← match l.values with
    | [] => some Rule.Event.detectiveOrigin
    | [v@(.key "区域" _)] => some (E.lit v)
    | _ => none
  let .b true ← read (Casting.every [
    Casting.no (Rule.Event.crowd Rule.Event.actual),Rule.Event.byCard.eq a,Deal.live.has a,
    Casting.no (Rule.Event.forbidden a),Casting.no (Rule.Event.forced a detective)]) | none
  let .bin .le lhs rhs := Rule.Event.reaches a (Rule.Event.findTitle Rule.Event.actual) | none
  let .n need ← read lhs | none
  let .n score ← read rhs | none
  guard (x ≤ need)
  return limit want (need-x) score

theorem interval_support {x need score : Nat} (want : Bool) (le : x ≤ need) :
    contains (limit want (need-x) score) x = true ↔ want = decide (need ≤ score) := by
  rw [contains_iff,limit_iff,Nat.add_sub_of_le le]

def priority (s : State) (h : Target) (l : Label) : Bool :=
  let supported := do
    let x ← limitOf s
    let v ← h.head?
    let ("事件",[_,outcome]) ← v.msgs[(visible s v.seat).length]? | none
    guard (outcome == "发生" || outcome == "未发生")
    let d ← constraint s l (outcome == "发生")
    return contains d x
  supported.getD true

end Joint.Occurrence
