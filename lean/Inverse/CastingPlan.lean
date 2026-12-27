import Inverse.SwapAudit

/-! 首盘构造中的 F2 规则选择和带来源身份分配，见 docs/inverse/construction.md。
    此层不读取真实制作。属性、事件、初区等跨字段条件仍由组装后的 Casting.parse 检查。 -/
namespace Inverse.CastingPlan
open Lean Rule

structure Slot where
  front : String
  back : Option String
  sources : List (String × Nat)
  deriving DecidableEq

structure Plan where
  m : String
  y : String
  x : List String
  extra : List (String × Json)
  slots : List Slot
  outside : List String
  added : Option String

structure Distribution where
  y : String
  x : List String
  roles : List (String × Json)
  extra : List (String × Json)

def civilian : Slot := ⟨"平民", none, []⟩

/-- 只读取表达实际依赖的制作字段。所有选择共享同一份已检查的规则库。 -/
def rows (r : Row) (e : E) : Result (List V) := do
  let snap := restrict Casting.schema 0 ⟨r, [], [], []⟩
  let .many .seq _ xs ← eval Casting.library snap [] e | throw "制作表达未返回序列"
  return xs

def readSlot : V → Result Slot
  | .pair (.pair (.key _ front) back) (.many .bag _ ss) => do
    let other ← match back with
      | .null _ => pure none
      | .just (.key _ s) => pure (some s)
      | _ => throw "槽表里侧格式错误"
    let src ← ss.mapM fun v => do
      let .pair (.key _ k) (.n n) := v | throw "槽来源格式错误"
      return (k,n)
    return ⟨front, other, src⟩  -- 正式表达的袋已按完整来源值排序
  | _ => .error "槽表格式错误"

def field (k : String) (x : Option α) [ToJson α] : List (String × Json) :=
  x.toList.map fun v => (k, toJson v)

def makeBasis (scope : Row) (y : String) (x : List String) (b : Option Nat) : Row :=
  [("y", .key "规则" y), ("x", .many .seq Casting.ruleT (x.map (V.key "规则"))),
   ("extra.b", (b.map fun n => V.just (.n n)).getD (.null .nat))] ++ scope

def addField (basis : Row) (added : Option String) : Row :=
  ("extra.added", (added.map fun k => V.just (.key "身份" k)).getD (.null Casting.roleT)) :: basis

/-! 自带与槽的读取共享同一无序副线对。桶内保存原始表达和未改写的制作字段，
    碰撞、表达依赖改变、附参不一致时退回原读取。 -/
private structure Memo where
  basis : Row
  expr : E
  value : Result (List V)
  correct : value = rows basis expr

private abbrev Table := Std.HashMap UInt64 Memo

private def key (y : String) (x : List String) (added : Option (Option String)) : UInt64 :=
  let pair := match x with
    | [a,b] => if b < a then [b,a] else x
    | _ => x
  hash (y, pair, added)

private def entries (scope : Row) (ys : List String) (orders : List (List String)) : Table := Id.run do
  let mut table : Table := {}
  for y in ys do
    for x in orders do
      let [a,b] := x | continue
      if a ≥ b then continue
      let r := makeBasis scope y x none
      table := table.insert (key y x none) ⟨r, Casting.supplied, rows r Casting.supplied, rfl⟩
      let adds := if x.contains "LL.R9" then ["杀手","主谋","因果残片"].map some else []
      for added in none :: adds do
        let u := addField r added
        table := table.insert (key y x (some added)) ⟨u, Casting.slots, rows u Casting.slots, rfl⟩
  return table

private def share (table : Table) (k : UInt64) (r : Row) (e : E) : Result (List V) :=
  match table[k]? with
  | some m =>
    if m.expr == e && (m.basis == r || Swap.canShare m.basis r e) then m.value else rows r e
  | none => rows r e

private theorem share_eq (table : Table) (k : UInt64) (r : Row) (e : E) :
    share table k r e = rows r e := by
  unfold share
  split
  · rename_i m _
    split
    · rename_i test
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at test
      rw [m.correct, test.1]
      rcases test.2 with same | flip
      · rw [same]
      · simp only [rows,Swap.slot_eval_eq flip]
    · rfl
  · rfl

private abbrev Reader := String → List String → Option (Option String) → Row → E → Result (List V)

private def direct : Reader := fun _ _ _ => rows
private def shared (table : Table) : Reader := fun y x added => share table (key y x added)

private def generate (make : Row → List String → List (List String) → Table)
    (reader : Table → Reader) (m : String) : Result (List Plan) := do
  check Casting.schema 0 Casting.library
  let scope : Row := [("m", .key "模组" m)]
  let rules ← (← rows scope Casting.rules).mapM fun v => do
    let .pair _ (.pair (.key _ k) (.pair (.b y) _)) := v | throw "模组规则目录格式错误"
    return (k, y)
  let roles ← (← rows scope Casting.identities).mapM fun v => do
    let .pair _ (.pair _ (.pair (.key _ k) _)) := v | throw "模组身份目录格式错误"
    return k
  let ys := (rules.filter Prod.snd).map Prod.fst
  let xs := (rules.filter fun a => !a.2).map Prod.fst
  let orders := xs.flatMap fun first =>
    if m == "FS" then [[first]] else (xs.erase first).map fun second => [first, second]
  let table := make scope ys orders
  let read := reader table
  let mut out := []
  for y in ys do
    for x in orders do
      let variants : List (Option Nat) :=
        if x.contains "FS.R5" then [some 0, some 1, some 2] else [none]
      let alternates := if x.contains "WM.R11" then (ys.erase y).map some else [none]
      for b in variants do
        let basis := makeBasis scope y x b
        let supplied ← (← read y x none basis Casting.supplied).mapM fun v => do
          let .key _ k := v | throw "自带身份格式错误"
          return k
        let outside := roles.filter fun k =>
          k != "平民" && !supplied.contains k && !(m == "BTX+" && k == "因果残片")
        let additions := if x.contains "LL.R9" then
            (["杀手","主谋","因果残片"].filter fun k => !supplied.contains k).map some
          else []
        for added in none :: additions do
          let slots ← (← read y x (some added) (addField basis added) Casting.slots).mapM readSlot
          for y2 in alternates do
            let extra := field "b" b ++ field "added" added ++ field "y2" y2
            out := ⟨m,y,x,extra,slots,outside,added⟩ :: out
  return out.reverse

def originalPlans (m : String) : Result (List Plan) :=
  generate (fun _ _ _ => {}) (fun _ => direct) m

def plans (m : String) : Result (List Plan) :=
  if m == "FS" then originalPlans m else generate entries shared m

/-- 全称列表等价保留原顺序、出现次数和错误，不改变全局分页下标。 -/
theorem plans_eq (m : String) : plans m = originalPlans m := by
  have same : shared = fun _ => direct := by
    funext table y x added r e
    exact share_eq _ _ _ _
  unfold plans
  split
  · rfl
  · rw [same]
    rfl

def ordinary (names : List String) : List String :=
  names.filter fun a => a != "模仿犯" && a != "局外人"

/-- LL.R9 检查的是整份制作。局外人可承担密钥，追加槽不计入自带身份。 -/
def outsiders (names : List String) (p : Plan) : List (Option String) :=
  let opts := if names.contains "局外人" then p.outside.map some else [none]
  if !p.x.contains "LL.R9" then opts else
    let key := p.slots.any fun s => s.front == "密钥" && s.back.isNone
    opts.filter fun r => (key || r == some "密钥") == p.added.isNone

def fac : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * fac k

def permutations (ss : List Slot) : Nat :=
  fac ss.length / ss.eraseDups.foldl (fun d s => d * fac (ss.count s)) 1

/-- 按出现顺序减去整块，只在命中的块内继续反排。 -/
def chooseBlock (size : Slot → Nat) (pick : Slot → Nat → Option (List Slot)) :
    List Slot → Nat → Option (List Slot)
  | [], _ => none
  | s :: ss, i =>
    let block := size s
    if i < block then (pick s i).map (s :: ·)
    else chooseBlock size pick ss (i - block)

/-- 相同表里与相同来源袋的槽合为一类，删去一个该类后恰有 P·r/n 种排列。 -/
def unrank : Nat → List Slot → Nat → Nat → Option (List Slot)
  | 0, _, _, i => if i == 0 then some [] else none
  | n+1, ss, count, i =>
    chooseBlock (fun s => count * ss.count s / (n+1))
      (fun s => unrank n (ss.erase s) (count * ss.count s / (n+1))) ss.eraseDups i

/-- 普通平民 f 个。复制平民的 f 个选择分别多一个可覆盖模仿犯的分支。 -/
def variantCount (names : List String) (p : Plan) (f : Nat) : Nat :=
  let mimic := names.contains "模仿犯"
  let c := if mimic then names.length - 1 else 1
  if p.m == "BTX+" && f > 0 then c * f + (if mimic then f else 0) else c

def variants (names : List String) (p : Plan) (free : List String) :
    List (Option String × Option String) :=
  let copies := if names.contains "模仿犯" then (names.erase "模仿犯").map some else [none]
  copies.flatMap fun target =>
    if p.m != "BTX+" || free.isEmpty then [(target, none)] else
      let targets := if target.any free.contains then "模仿犯" :: free else free
      targets.map fun t => (target, some t)

@[inline] def padded (names : List String) (p : Plan) : List Slot :=
  p.slots ++ List.replicate ((ordinary names).length - p.slots.length) civilian

def size (names : List String) (p : Plan) : Nat :=
  let n := (ordinary names).length
  if p.slots.length > n then 0 else
    let slots := padded names p
    permutations slots *
      (outsiders names p).length * variantCount names p (slots.count civilian)

def card (name : String) (s : Option Slot) : String × Json :=
  let role := s.map fun x => Json.mkObj [("front", toJson x.front), ("back", toJson x.back)]
  (name, Json.mkObj [("name", toJson name), ("role", role.getD .null),
                       ("sources", toJson ((s.map Slot.sources).getD []))])

def freeCards (table : List (String × Slot)) : List String :=
  (table.filter fun row => row.2 == civilian).map Prod.fst

def assignCard (table : List (String × Slot)) (outside : Option String) (name : String) :
    Option (String × Json) := do
  if name == "模仿犯" then return card name none
  if name == "局外人" then return card name (some ⟨← outside, none, []⟩)
  return card name (some (← table.lookup name))

def distribute (names : List String) (p : Plan) (table : List (String × Slot))
    (outside : Option String) (choice : Option String × Option String) :
    Option Distribution := do
  let roles ← names.mapM (assignCard table outside)
  return ⟨p.y, p.x, roles, p.extra ++ field "copy" choice.1 ++ field "t" choice.2⟩

/-- 对固定无重复名单，按普通卡排列、局外人、复制与覆盖混合进制直接访问。 -/
def get? (names : List String) (p : Plan) (i : Nat) : Option Distribution := do
  let base := ordinary names
  guard (p.slots.length ≤ base.length)
  let slots := padded names p
  let count := permutations slots
  let options := outsiders names p
  let v := variantCount names p (slots.count civilian)
  guard (i < count * options.length * v)
  let assigned ← unrank base.length slots count (i / v / options.length)
  let outside ← options[i / v % options.length]?
  let table := base.zip assigned
  let choice ← (variants names p (freeCards table))[i % v]?
  distribute names p table outside choice

end Inverse.CastingPlan
