import Inverse.CastingPlan
import Inverse.Solve

/-! 见 docs/inverse/construction.md。只读主人公规范历史，不接受制作起点。
    先确定有限块的长度，再直接访问请求的下标。 -/
namespace Inverse.Opening
open Lean Rule Rule.Machine

abbrev Fields := List (String × Json)
abbrev Positions := List (String × String)
abbrev Day := Nat × String × String

structure Board where
  m : String
  loops : Nat
  days : Nat
  calendar : List Day
  fixed : Fields
  places : Positions
  paths : List (List Label)

def messageRows (ms : List Observation.Message) : List (List String) :=
  ms.flatMap fun (kind,args) =>
    if kind == "盘面" then args.splitBy (fun x _ => x != ";") else []

def seatMessages (v : Json) : Result (List Observation.Message) := do
  let ms ← v.getObjValAs? (List Observation.Message) "messages"
  unless (ms.filter (fun m => m.1 == "手牌")).length == 1 &&
      ms.getLast?.any (fun m => m.1 == "手牌") do
    throw "首盘须含第一轮正常复原后完整的手牌消息，其他截点请用 solve"
  return ms

def openingPaths (a : Audience) (m leader : String) (d : Option Nat)
    (places : Positions) (msgs : List (List Observation.Message)) : List (List Label) :=
  let people := ["0","1","2"]
  let auto : Label := ⟨.auto,[]⟩
  let head : List Label := [⟨.pick people,[.key "席" leader]⟩,auto]
  let area : List Label := (places.lookup "手下").toList.map fun z =>
    ⟨.pick ["J"],[.key "区域" z]⟩
  let vote : Label := if d == some 1 then ⟨.pick people,[.b false]⟩ else auto
  let draws : List (List Label) := if m != "LL" then [[]] else
    Finale.orders.filterMap fun (name,letters) =>
      if (a.seats.zip msgs).all fun (i,ms) =>
         (people.zip letters).lookup i |>.any fun letter => ms.contains ("字母",[letter])
      then some [⟨.draw,[.key "文本" name]⟩] else none
  draws.map fun draw => head ++ area ++ draw ++ [vote,auto]

def ValidBoard (b : Board) : Prop :=
  let names := b.places.map Prod.fst
  names.eraseDups.length = names.length ∧ "转校生" ∉ names ∧ 0 < b.loops ∧ 0 < b.days

def parseBoard (a : Audience) (h : String) : Result {b // ValidBoard b} := do
  let j ← Json.parse h
  let views ← if a == .team then do pure (← j.getArr?).toList else pure [j]
  let v :: _ := views | throw "缺少观察"
  let init ← v.getObjVal? "initial"
  let msgs ← views.mapM seatMessages
  let rows := messageRows (msgs.headD [])
  unless rows.contains ["阶段","=","轮初",";"] do throw "缺少首轮正常复原"
  let some leader := rows.findSome? (fun
    | ["队长","=",i,";"] => some i
    | _ => none) | throw "缺少首队长"
  let places := rows.filterMap fun
    | ["角色",name,"=",area,"活",";"] => some (name,area)
    | _ => none
  let names := places.map Prod.fst
  if bad : names.eraseDups.length != names.length || names.contains "转校生" ||
      names.contains "临时工？" || names.length > Deal.characterNames.length then
    throw "首轮复原角色不合法"
  else
    let m ← init.getObjValAs? String "m"
    let d ← init.getObjValAs? (Option Nat) "d"
    let loops ← init.getObjValAs? Nat "loops"
    let days ← init.getObjValAs? Nat "days"
    if zero : loops == 0 || days == 0 then throw "轮数和天数须为正数"
    else
      let cal ← init.getObjValAs? (List Day) "calendar"
      let fixed := [("m",toJson m),("seats",toJson 4),("talk",← init.getObjVal? "talk"),
        ("special",.str ""),("loops",toJson loops),("days",toJson days),("title",.str "")] ++
        (if m == "LL" then [] else [("d",toJson d)])
      return ⟨⟨m,loops,days,cal,fixed,places,openingPaths a m leader d places msgs⟩,by
        simp only [Bool.or_eq_true,not_or,bne_iff_ne,List.contains_iff_mem] at bad
        simp only [Bool.or_eq_true,not_or,beq_iff_eq] at zero
        exact ⟨Decidable.byContradiction bad.1.1.1,bad.1.1.2,
          Nat.pos_of_ne_zero zero.1,Nat.pos_of_ne_zero zero.2⟩⟩

def board (a : Audience) (h : String) : Result Board :=
  (parseBoard a h).map Subtype.val

theorem board_valid {a h b} (ok : board a h = .ok b) : ValidBoard b := by
  unfold board at ok
  cases he : parseBoard a h <;> rw [he] at ok
  case error => contradiction
  case ok v =>
    cases ok
    exact v.property

def boards : List String :=
  match Constants.boards with
  | .many _ _ vs => vs.filterMap fun | .key _ s => some s | _ => none
  | _ => []

def incidentRows : List V :=
  match Constants.incidents with
  | .many _ _ vs => vs
  | _ => []

def dayOptions (m : String) (names : List String) (day : Day) (entry : V) : List Json :=
  match entry with
  | .pair (.key _ scope) (.pair (.key _ eid) (.key _ label)) =>
    if scope != m || (label != day.2.1 && eid != "MZ.E3") then [] else
      let actors := if ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"].contains eid then boards else names
      actors.map fun who => Json.mkObj [
        ("day",toJson day.1),("title",toJson day.2.1),("note",toJson day.2.2),
        ("event",toJson eid),("actor",toJson who),("secret",.str "")]
  | _ => []

/-- 单日的全部真实事件与当事人，保留有同名普通事件时的 MZ.E3。 -/
def options (m : String) (names : List String) (day : Day) : List Json :=
  incidentRows.flatMap (dayOptions m names day)

def productSize (xs : List (List Json)) :=
  xs.foldl (fun n ys => n * ys.length) 1

def calendarAt : List (List Json) → Nat → Option (List Json)
  | [],i => if i == 0 then some [] else none
  | vs :: rest,i => do
    let first ← vs[i % vs.length]?
    return first :: (← calendarAt rest (i / vs.length))

structure Roster where
  places : Positions
  calendar : List (List Json)
  loops : Nat
  days : Nat
  territory : Nat

def rosters (b : Board) : List Roster :=
  let visible := b.places.lookup "神灵" |>.isSome
  let god := if visible || b.loops == 1 then [false] else [false,true]
  god.flatMap fun g => [false,true].map fun t =>
    let places := b.places ++ (if g then [("神灵","神社")] else []) ++
      (if t then [("转校生","学校")] else [])
    let names := places.map Prod.fst
    ⟨places,b.calendar.map (options b.m names),if g then b.loops-1 else 1,
      if t then b.days else 1,if names.contains "大人物" then boards.length else 1⟩

structure Block where
  roster : Roster
  plan : CastingPlan.Plan
  calendars : Nat
  size : Nat

def blocks (b : Board) : Result (List Block) := do
  let plans ← CastingPlan.plans b.m
  if plans.isEmpty then throw "不支持的模组"
  return (rosters b).flatMap fun r =>
    let count := productSize r.calendar
    let factor := count * r.loops * r.days * r.territory
    plans.filterMap fun p =>
      let size := factor * CastingPlan.size (r.places.map Prod.fst) p
      if size == 0 then none else some ⟨r,p,count,size⟩

def attachOrigin (places : Positions) (entry : String × Json) : Option Json := do
  let area ← places.lookup entry.1
  return entry.2.setObjVal! "origin" (if entry.1 == "手下" then .null else toJson area)

/-- 下标拆分后，按已选日历、登场坐标、领地与身份分配组装规范代表。 -/
def assemble (b : Board) (r : Roster) (cal : List Json) (loop day territory : Nat)
    (dist : CastingPlan.Distribution) : Option Json := do
  let names := r.places.map Prod.fst
  let mut extra := dist.extra
  if names.contains "神灵" then
    let n := if (b.places.lookup "神灵").isSome then 1 else 2 + loop
    extra := ("loop",toJson n) :: extra
  if names.contains "转校生" then extra := ("day",toJson (1 + day)) :: extra
  if names.contains "大人物" then
    extra := ("territory",toJson (← boards[territory]?)) :: extra
  if names.contains "仙人" then extra := ("limit",toJson 0) :: extra
  let roster ← dist.roles.mapM (attachOrigin r.places)
  return Json.mkObj (b.fixed ++ [("calendar",toJson cal),("roster",toJson roster),
    ("extra",Json.mkObj extra),("y",toJson dist.y),("x",toJson dist.x)])

def configuration (b : Board) (block : Block) (i : Nat) : Option Json := do
  let r := block.roster
  let cal ← calendarAt r.calendar (i % block.calendars)
  let u := i / block.calendars
  let v := u / r.loops
  let w := v / r.days
  let dist ← CastingPlan.get? (r.places.map Prod.fst) block.plan (w / r.territory)
  assemble b r cal (u % r.loops) (v % r.days) (w % r.territory) dist

structure Page where
  total : Nat
  texts : List String
  next : Option Nat

/-- 仅构造页区间与当前块交集中的项。保留生成失败的位置，不让后继项前移。 -/
def pageSlice (b : Board) : List Block → Nat → Nat → List (Option String)
  | [], _, _ => []
  | block :: rest, offset, limit =>
    if limit = 0 then [] else
      let remaining := block.size - offset
      let here := (List.range' offset (min limit remaining)).map fun i =>
        (configuration b block i).map Json.compress
      here ++ pageSlice b rest (offset - block.size) (limit - remaining)

def page (b : Board) (offset limit : Nat) : Result Page :=
  if limit = 0 then .error "limit 必须大于零" else
  match blocks b with
  | .error e => .error e
  | .ok bs =>
    match (pageSlice b bs offset limit).mapM id with
    | none => .error "制作块下标越界"
    | some out =>
      let total := bs.foldl (fun n x => n + x.size) 0
      let stop := offset + out.length
      .ok ⟨total,out,if stop < total then some stop else none⟩

end Inverse.Opening
