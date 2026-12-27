import Model.Tables
namespace Forward

structure Day where
  day : Nat
  title : String
  note : String
  event : String
  actor : String
  secret : String
  deriving Repr, Inhabited, DecidableEq

abbrev Source := List (String × Nat)

structure Casting where
  name : String
  role : Option Role
  origin : Option String
  sources : Source
  deriving Repr, Inhabited, DecidableEq

structure Extras where
  b : Option Nat := none
  t : Option String := none
  added : Option String := none
  copy : Option String := none
  territory : Option String := none
  limit : Option Nat := none
  loop : Option Nat := none
  day : Option Nat := none
  y2 : Option String := none
  deriving Repr, Inhabited, DecidableEq

structure Config where
  m : String
  loops : Nat
  days : Nat
  talk : Nat
  seats : Nat
  special : String
  d : Option Nat
  calendar : List Day
  title : String
  y : String
  x : List String
  roster : List Casting
  extra : Extras
  deriving Repr, Inhabited, DecidableEq

namespace Config
def names (c : Config) := c.roster.map Casting.name
def selected (c : Config) := c.y :: c.x
def roles (c : Config) := Tables.identities.filter (fun v => (c.m ++ ".I").toList.isPrefixOf v.key.toList)
def events (c : Config) := Tables.incidents.filter (fun v => (c.m ++ ".E").toList.isPrefixOf v.key.toList)
def rules (c : Config) := Tables.rules.filter (fun v => (c.m ++ ".R").toList.isPrefixOf v.key.toList)
def find (c : Config) (a : String) := c.roster.find? (·.name == a)
def base (c : Config) (a : Casting) : Option Casting := do
  if a.name != "模仿犯" then return a
  let v ← c.find (← c.extra.copy)
  return {v with name := a.name, origin := a.origin}

def originalRole (c : Config) (a : Casting) : Option Role := do
  let raw ← (← c.base a).role
  if c.m == "BTX+" && c.extra.t == some a.name then return ⟨"因果残片",none⟩
  return raw

def ordinary (a : Casting) := a.name != "模仿犯" && a.name != "局外人"
def common : Role := ⟨"平民",none⟩

def needsAdded (c : Config) :=
  c.x.contains "LL.R9" && !c.roster.any (·.role == some ⟨"密钥",none⟩)

def commonCards (c : Config) :=
  c.roster.filter fun a => ((c.base a).bind Casting.role) == some common

def contributions (c : Config) : List (Role × String × Nat) :=
  c.rules.flatMap fun r =>
    if !c.selected.contains r.key then [] else
    r.slots.filterMap fun (role,n) =>
      let count := if r.key == "FS.R5" && role.front == "暴徒" then c.extra.b.getD 0 else n
      if count == 0 then none else some (role,r.key,count)

def supplied (c : Config) :=
  c.contributions.flatMap fun (r,_) => r.front :: r.back.toList

def slots (c : Config) : List (Role × Source) :=
  let items := c.contributions
  let regular := (items.map Prod.fst).eraseDups.flatMap fun r =>
    let sources := (items.filter (·.1 == r)).map Prod.snd
    let total := (sources.map Prod.snd).sum
    let cap := if r.back.isSome then none else (c.roles.find? (·.name == r.front)).bind Identity.cap
    if cap.getD total < total then List.replicate (cap.getD total) (r,sources)
    else sources.flatMap fun s => List.replicate s.2 (r,[s])
  match c.extra.added with
  | some r => (⟨r,none⟩,[("LL.R9",1)]) :: regular
  | none => regular

def options (c : Config) (r : Role) :=
  ((c.slots.filter (·.1 == r)).map Prod.snd).eraseDups

def slotSource (c : Config) (a : Casting) : Source :=
  if !ordinary a then [] else
  let opts := c.options (a.role.getD common)
  if a.sources.isEmpty then
    match opts with
    | [src] => src
    | _ => []
  else (opts.find? (bagEq a.sources)).getD []

def allocation (c : Config) : Bool :=
  let used := c.roster.filterMap fun a =>
    if ordinary a && a.role != some common then some (a.role.getD common,c.slotSource a) else none
  bagEq used c.slots &&
  c.roster.all fun a =>
    (a.sources.isEmpty || !(c.slotSource a).isEmpty) &&
    (if a.name == "模仿犯" then a.role.isNone && c.extra.copy.any (fun t => t != a.name && c.names.contains t)
     else if a.name == "局外人" then a.role.any fun r =>
       r.back.isNone && c.roles.any (·.name == r.front) && !c.supplied.contains r.front &&
       !(c.m == "BTX+" && r.front == "因果残片")
     else a.role.isSome)

def correctDay (c : Config) (e : Day) : Bool :=
  e.day > 0 && e.day <= c.days &&
  c.events.any (fun v => v.key == e.event && (v.name == e.title || v.key == "MZ.E3")) &&
  if ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"].contains e.event then boards.contains e.actor
  else c.names.contains e.actor &&
    c.calendar.all fun f => f.actor != e.actor || f.day == e.day ||
      (f.event == e.event && ["MZ.E10","MC.E10"].contains e.event)

def calendarOK (c : Config) :=
  decide (c.calendar.map Day.day).Nodup && c.calendar.all c.correctDay &&
  (!c.x.contains "MZ.R9" || c.calendar.any (·.event == "MZ.E8"))

def castOK (c : Config) (a : Casting) : Bool := Id.run do
  let some k := Tables.characters.find? (·.name == a.name) | return false
  if k.name == "临时工？" then return false
  if k.name == "手下" then
    if a.origin.isSome then return false
  else if !a.origin.any k.starts.contains then return false
  let some baseCard := c.base a | return false
  let some r := baseCard.role | return false
  if r.back.isSome then return true
  let actor := c.calendar.any (·.actor == a.name)
  let src := (c.slotSource {baseCard with name := if a.name == "模仿犯" then c.extra.copy.getD "" else a.name}).map Prod.fst
  let has := fun (s : String) => src.contains s
  let girl := (r.front == "关键人物" && ["BTX.R1","BTX+.R1","HSA.R7"].any has) ||
    (["关键人物","因果残片"].contains r.front && has "LL.R1") ||
    (r.front == "爱丽丝" && has "AHR.R9")
  let ignores := c.roles.any fun i => i.name == r.front && i.traits.any (·.endsWith "无视友好")
  return !(a.name == "AI" && r == common) && !(a.name == "妹妹" && ignores) &&
    (!["强迫症","双胞胎","愚者","祭品","怪杰"].contains r.front || actor) &&
    !(r.front == "侦探" && actor) && (!girl || k.attrs.contains "少女") &&
    (!(has "MZ.R2" && r.front == "忍者") || k.attrs.contains "男性")

def hasSex (c : Config) (role : String) (attrs : List String) :=
  c.roster.any fun a => (c.base a).bind Casting.role == some ⟨role,none⟩ &&
    Tables.characters.any (fun k => k.name == a.name && attrs.any k.attrs.contains)

def sexesOK (c : Config) :=
  let male := ["男性","少年"]
  let female := ["女性","少女"]
  c.y != "HSA.R5" || (c.hasSex "吸血鬼" male && c.hasSex "关键人物" female) ||
    (c.hasSex "吸血鬼" female && c.hasSex "关键人物" male)

def parameterDomain (c : Config) : List (String × Bool × Bool) :=
  let has := c.names.contains
  let x := c.extra
  [("b",c.x.contains "FS.R5",x.b.isSome),("copy",has "模仿犯",x.copy.isSome),
   ("limit",has "仙人",x.limit.isSome),("day",has "转校生",x.day.isSome),
   ("loop",has "神灵",x.loop.isSome),("territory",has "大人物",x.territory.isSome),
   ("y2",c.x.contains "WM.R11",x.y2.isSome),("added",c.needsAdded,x.added.isSome),
   ("t",c.m == "BTX+" && !c.commonCards.isEmpty,x.t.isSome)]

def parametersOK (c : Config) : Bool :=
  let x := c.extra
  c.parameterDomain.all (fun (_,needed,given) => needed == given) &&
  x.b.all (· <= 2) && x.territory.all boards.contains &&
  x.day.all (fun d => 1 <= d && d <= c.days) && x.loop.all (fun l => 1 <= l && l <= c.loops) &&
  x.y2.all (fun y => c.names.contains "情报商" && y != c.y && c.rules.any (fun r => r.y && r.key == y)) &&
  x.added.all (fun r => ["杀手","主谋","因果残片"].contains r && !c.supplied.contains r) &&
  x.t.all (fun t => c.commonCards.any (·.name == t))

def inScope (c : Config) := modules.contains c.m && c.seats == 4 && c.special == ""
def missing (c : Config) : Option String := Id.run do
  if c.m != "LL" && c.d.isNone then return some "d"
  for (k,needed,given) in c.parameterDomain do
    if needed && !given then return some k
  for a in c.roster do
    if a.name != "模仿犯" && a.role.isNone then return some a.name
    if a.name != "手下" && a.origin.isNone then return some a.name
    if ordinary a && a.sources.isEmpty && (c.options (a.role.getD common)).length > 1 then
      return some ("槽来源 " ++ a.name)
  return none

def switchOK (c : Config) :=
  if c.m == "LL" then c.d.isNone && c.talk == 0
  else c.d.any (· <= 1) && c.talk <= 1

def rulesOK (c : Config) :=
  c.x.length == (if c.m == "FS" then 1 else 2) && decide c.x.Nodup &&
  c.rules.any (fun r => r.y && r.key == c.y) &&
  c.x.all fun k => c.rules.any fun r => !r.y && r.key == k

def castAll (c : Config) := decide c.names.Nodup && c.roster.all c.castOK && c.sexesOK

def Valid (c : Config) : Prop :=
  c.inScope = true ∧ c.missing = none ∧ c.switchOK = true ∧
  (0 < c.loops ∧ 0 < c.days) ∧ c.rulesOK = true ∧ c.parametersOK = true ∧
  c.calendarOK = true ∧ c.allocation = true ∧ c.castAll = true
end Config

inductive Diagnosis where
  | outside | absent (key : String) | conflict (key : String) | unknown (key : String)
  deriving Repr, DecidableEq

def validate (c : Config) (unresolved : Option String := none) : Except Diagnosis Config :=
  if !c.inScope then .error .outside
  else if c.missing.isSome then .error (.absent (c.missing.getD ""))
  else if !c.switchOK then .error (.conflict "F9")
  else if c.loops == 0 || c.days == 0 then .error (.conflict "轮日")
  else if !c.rulesOK then .error (.conflict "Y/X")
  else if !c.parametersOK then .error (.conflict "附参")
  else if !c.calendarOK then .error (.conflict "日历")
  else if !c.allocation then .error (.conflict "槽分配")
  else if !c.castAll then .error (.conflict "角色约束")
  else match unresolved with
  | some k => .error (.unknown k)
  | none => .ok c

end Forward
