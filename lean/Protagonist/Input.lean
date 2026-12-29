import Protagonist.Observation
import Protagonist.Family

namespace Joint
open Lean Rule

def objFields (j : Json) (required : List String) (optional : List String := []) : Except String Unit := do
  let o ← j.getObj?
  let ks := o.fold (fun ls k _ => k :: ls) ([] : List String)
  unless required.all ks.contains && ks.all (required ++ optional).contains do throw "字段缺失或越权"

structure Header where
  m : String
  loops : Nat
  days : Nat
  talk : Nat
  d : Option Nat
  calendar : List (Nat × String × String)
  rules : List String
  roles : List String
  incidents : List String
  deriving DecidableEq, Repr

def readHeader (j : Json) : Except String Header := do
  objFields j ["m","loops","days","talk","d","calendar","rules","roles","incidents","secret"]
  unless (← j.getObjVal? "secret") == Json.null do throw "不接收制作秘密"
  let ds : List (Nat × String × String) ← j.getObjValAs? _ "calendar"
  return ⟨← j.getObjValAs? _ "m",← j.getObjValAs? _ "loops",← j.getObjValAs? _ "days",
    ← j.getObjValAs? _ "talk",← j.getObjValAs? _ "d",ds.mergeSort (fun u v => u.1 ≤ v.1),
    ← j.getObjValAs? _ "rules",← j.getObjValAs? _ "roles",← j.getObjValAs? _ "incidents"⟩

structure Query where
  audience : String
  header : Header
  target : Target
  headers : List Header := []
  deriving DecidableEq, Repr

def Query.agrees (q : Query) (c : Json) (s : Machine.State) : Bool :=
  (q.target.map View.seat).all fun seat =>
    ((Protocol.first Round.program s c seat).bind readHeader).toOption == some q.header

def Query.extendsOld (q old : Query) :=
  q.audience == old.audience && decide (q.header = old.header) &&
    decide (q.headers = old.headers) && decide (q.target.map View.seat = old.target.map View.seat) &&
    (old.target.zip q.target).all fun (a,b) =>
      a.seat == b.seat && decide (a.msgs <+: b.msgs) && decide (a.counts <+: b.counts)

def Query.rows (q : Query) : List (List String) :=
  let before := q.target.head!.msgs.takeWhile (·.1 != "手牌")
  let panels := (before.filter (·.1 == "盘面")).map fun m => panelRows m.2
  (panels.find? (·.contains ["阶段","=","轮初"])).getD []

def Query.seed (q : Query) : Seed :=
  let i := q.header
  let cast := q.rows.filterMap fun row => match row with
    | ["角色",a,"=",z,"活"] => some (a,z)
    | _ => none
  ⟨i.m,i.talk,i.loops,i.days,i.d,i.calendar,cast⟩

def pastBoundary (k : String) : Bool :=
  ["资格","复原","作答","判定","C推理","整组判定"].contains k

def readable (m : Msg) : Bool :=
  match m.1 with
  | "盘面" => !m.2.isEmpty && m.2.getLast? == some ";" &&
      (panelRows m.2).all fun row => row.contains "="
  | "手牌" | "复原" => m.2.length % 2 == 0
  | "同时" => m.2.length ≥ 2 && m.2.all History.resultKinds.contains
  | "暗置" => m.2.length == 3
  | "字母" => m.2.length == 1 && ["A","B","C"].contains m.2.head!
  | k => pastBoundary k || ["商议","选择","跟随","授予","封锁","揭示","失败","事件","无现象",
        "主人公死亡","参数","当事人","公开X","声明X","X","同身份","友好声明","拒绝","终局"].contains k

inductive Intake where
  | accepted (q : Query)
  | conflict (q : Query) (reason : String)
  | outside

def seatsFor (a : String) (permission : Bool) : Except String (List String) := do
  let ids := ["0","1","2"]
  if a == "joint" && permission then return ids
  if ids.contains a then return [a]
  throw "需指定主人公单席或明示联合授权"

/-- 多条回执必须显式提供组界，单条或空列时分组唯一。 -/
def readGroups (j : Json) (totals : List Nat) : Except String (List (List Nat)) := do
  let groups ← match j.getObjVal? "choiceGroups" with
    | .ok value => fromJson? (α := List (List Nat)) value
    | .error _ => match totals.sum with
      | 0 => pure []
      | 1 => pure [totals]
      | _ => throw "多条选择回执需要授权选择组"
  unless groups.all (fun row => row.length == totals.length && row.any (· != 0)) do
    throw "选择组维数错误或为空"
  unless totals.zipIdx.all (fun (n,k) => (groupColumn groups k).sum == n) do
    throw "选择组与回执重数不符"
  return groups

def intake (j : Json) : Except String Intake := do
  let a ← j.getObjValAs? _ "audience"
  let allow ← if (j.getObjVal? "authorized").isOk then j.getObjValAs? _ "authorized" else pure false
  let ids ← seatsFor a allow
  let vs : List Json ← j.getObjValAs? _ "views"
  unless vs.length == ids.length do throw "观察列数量错误"
  let cols : List (Header × View) ← (ids.zip vs).mapM fun (seat,v) => do
    objFields v ["initial","messages"] ["seat"]
    if let .ok id := v.getObjVal? "seat" then
      unless id == .str seat do throw "观察列席序错误"
    let hd ← readHeader (← v.getObjVal? "initial")
    let msgs : List Msg ← v.getObjValAs? _ "messages"
    unless msgs.all readable do throw "消息越权或格式无效"
    return (hd, View.mk seat (msgs.map canon) [])
  let groups ← readGroups j (cols.map fun (_,v) => v.msgs.countP (fun m => m.1 == "选择"))
  let cols := cols.zipIdx.map fun ((hdr,v),k) => (hdr,{v with counts := groupColumn groups k})
  let (hd,_)::_ := cols | throw "缺少初见"
  let q : Query := ⟨a,hd,cols.map Prod.snd,cols.map Prod.fst⟩
  let empty := q.target.all (·.msgs.isEmpty)
  if !["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"].contains hd.m ||
      q.target.any (fun v => (!empty && !(v.msgs.any (·.1 == "手牌"))) || v.msgs.any (pastBoundary ·.1)) then
    return .outside
  if cols.any (fun p => decide (p.1 ≠ hd)) then
    return .conflict q "F4 初见的公开字段在三席必须一致"
  if hd.m == "LL" && !empty then
    let letters := q.target.map (fun v => (v.msgs.filter (·.1 == "字母")).map Prod.snd)
    if letters.any (·.length != 1) || letters.eraseDups.length != letters.length then
      return .conflict q "LL 首轮仅一次双射，每席恰得一个字母且各席互异"
  return .accepted q

end Joint
