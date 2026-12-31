import Protagonist.ModulePanel

/-! 在同一受限制作上按整槽出现下标建身份轴。先读复制对象，再作十周年覆面，
    复原后临时工与临时工？使用不同读法。格中保留完整的原始 Slot。 -/
namespace Joint.ModuleSupport
open Support

abbrev Assigned := List (String × Slot)
def civilian : Slot := ⟨"平民",none,[]⟩

structure Scope where
  m : String
  plan : Structure
  names : List String
  assigned : Assigned
  copy : Option String
  target : Option String
  days : Option Make.Calendar
  extras : Option Lean.Json

def optionText (ex : Option Lean.Json) (key : String) : Option String := do
  let j ← ex
  (j.getObjValAs? String key).toOption

def optionNumber (ex : Option Lean.Json) (key : String) : Option Nat := do
  let j ← ex
  (j.getObjValAs? Nat key).toOption

def Scope.origin (p : Scope) (a : String) :=
  let card := if a == "临时工？" then "临时工" else a
  if card == "模仿犯" then p.copy.getD card else card

def Scope.options (p : Scope) (a : String) : List Slot :=
  let host := p.origin a
  match p.assigned.lookup host with
  | some r => [r]
  | none =>
    if host == "局外人" then p.plan.outsiders.map (fun k => ⟨k,none,[]⟩)
    else p.plan.slots ++ [civilian]

def numbers (n : Nat) := (List.range n).map toString
def Scope.axis (p : Scope) (a : String) : Axis :=
  ("面/" ++ p.origin a,numbers (p.options a).length)

def Scope.read (p : Scope) (a i : String) : Option Slot := do
  let k ← i.toNat?
  (p.options a)[k]?

def Scope.initial (p : Scope) (a : String) (base : Slot) : Slot :=
  let host := if a == "临时工？" then "临时工" else a
  if p.m == "BTX+" && p.target == some host then ⟨"因果残片",none,[]⟩ else base

def Scope.face (p : Scope) (a : String) (base : Slot) : Slot :=
  if a == "临时工" then civilian else p.initial a base

/-- 复原后 G5 与 G2 读点。没有将当前身份反写成制作槽。 -/
def Scope.dealt (p : Scope) (s : Panel) (a : String) (base : Slot) : String :=
  let r := p.face a base
  if p.plan.y == "MZ.R1" && (s.attached.lookup a).isSome then "关键人物"
  else if s.meter % 2 == 1 then r.back.getD r.front else r.front

def Scope.current (p : Scope) (s : Panel) (a : String) (base : Slot) : String :=
  let raw := p.dealt s a base
  let virus := raw == "平民" && (p.plan.x.contains "BTX.R8" || p.plan.x.contains "BTX+.R8") &&
    3 ≤ s.uneasy a
  let opposite := p.plan.x.contains "AHR.R10" && s.meter % 2 == 1 &&
    ["平民","因果残片"].contains raw && 2 ≤ s.variety a
  let corpse := p.plan.y == "HSA.R1" && s.dead.contains a && ["平民","胆小鬼","纸老虎"].contains raw
  if s.live a && (virus || opposite) then "杀人狂" else if corpse then "丧尸" else raw

def traits (m r : String) : List String :=
  (Make.table Rule.Constants.identities).flatMap fun
    | .pair (.key _ scope) (.pair _ (.pair (.key _ name) (.pair _ xs))) =>
      if scope == m && name == r then
        (Make.table xs).filterMap fun | .key _ k => some k | _ => none
      else []
    | _ => []

def Scope.immune (p : Scope) (s : Panel) (a role : String) : Bool :=
  (traits p.m role).contains "不死" &&
    !(p.m == "HSA" && role == "纸老虎" && 2 ≤ s.uneasy a)

def Scope.ignores (p : Scope) (s : Panel) (a role : String) : Bool × Bool × Bool :=
  let flags := traits p.m role
  let force := flags.contains "必定无视友好" || 0 < s.count a "绝" ||
    (role == "纸老虎" && 2 ≤ s.uneasy a)
  let puppet := flags.contains "傀儡无视友好"
  let convert := p.plan.x.contains "AHR.R6"
  let any := flags.contains "无视友好" || force || puppet ||
    (role == "密钥" && p.plan.x.contains "LL.R9")
  let yes := s.count a "希" == 0 && any
  (yes,yes && force && !convert,yes && (puppet || convert))

/-- 在局部表中固定一个读点。重复选中同一轴时，仍读同一原始槽。 -/
structure Test where
  axis : Axis
  holds : String → Bool

def Scope.slot (p : Scope) (a : String) (ok : Slot → Bool) : Test :=
  ⟨p.axis a,fun i => (p.read a i).any ok⟩

def Scope.atRole (p : Scope) (s : Panel) (a : String) (ok : String → Bool) :=
  p.slot a fun base => ok (p.current s a base)

def Test.require (t : Test) (key : String) := Factor.unary key t.axis t.holds
def guardRow (key : String) (ok : Bool) := Factor.guard key "守卫" ok

def pairRow (reason : String) (a b : Axis) (ok : String → String → Bool) : Factor :=
  if h : a.1 = b.1 then
    Factor.unary reason a (fun i => b.2.contains i && ok i i)
  else Factor.binary reason a b h ok

/-- 一个来源见证选择器，候选读值仍来自同一组身份轴，与其余时点共用。 -/
def someRows (key : String) (tests : List Test) : List Factor :=
  let options := ("来源/" ++ key,numbers tests.length)
  if tests.isEmpty then [guardRow key false] else
  tests.zipIdx.map fun (t,i) =>
    pairRow key options t.axis (fun which value => which != toString i || t.holds value)

def Scope.possible (p : Scope) (s : Panel) (a r : String) : Bool :=
  (p.options a).any fun slot => p.current s a slot == r

def Scope.certain (p : Scope) (s : Panel) (a r : String) : Bool :=
  (p.options a).all fun slot => p.current s a slot == r

def Scope.cover (p : Scope) : List Factor :=
  match p.target with
  | none => []
  | some a => [(p.slot a (fun r => r.front == "平民" && r.back.isNone)).require "F2.t/复制后平民"]

def candidatePlans (m y : String) (x : List String) (ex : Option Lean.Json)
    (loaded : Option Structure) : Option (List Structure) :=
  match loaded with
  | some p => some [p]
  | none =>
    let additions := if x.contains "LL.R9" && ex.isNone then
      [none,some "杀手",some "主谋",some "因果残片"] else [optionText ex "added"]
    additions.mapM fun added => (Make.loadSlots m {y,x,added}).toOption

def scopes (m : String) (ps : List Structure) (names : List String) (assigned : Assigned)
    (days : Option Make.Calendar) (ex : Option Lean.Json) : List Scope :=
  let copies := if ex.isSome || !(names.contains "模仿犯") then [optionText ex "copy"]
    else (names.erase "模仿犯").map some
  let targets := if m == "BTX+" && ex.isNone then
    none :: (names.erase "局外人").map some else [optionText ex "t"]
  ps.flatMap fun plan => copies.flatMap fun copy => targets.map fun t =>
    ⟨m,plan,names,assigned,copy,t,days,ex⟩

end Joint.ModuleSupport
