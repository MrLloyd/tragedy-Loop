import Protagonist.Protocol

/-! 从真实 LL 134 步前缀向后独立枚举原值，再取同一处实际首步筛查。 -/
namespace Audit.ChainInterval
open Lean Rule Rule.Machine Joint

def check (b : Bool) (why : String) : Except String Unit := do
  unless b do throw why

def input (xs : Array String) (line : Nat) : Except String (Json × List Json) := do
  let a ← Json.parse xs[line-1]!
  let b ← Json.parse xs[line]!
  return (← a.getObjVal? "config",← b.getObjValAs? (List Json) "labels")

def play (s : State) (js : List Json) : Except String State :=
  js.foldlM (Protocol.takeStep Round.program) s

def goal (cfg : Json) (s : State) (a : String) : Except String Target := do
  let w ← Protocol.groupedView Round.program s cfg a (a == "joint") s.log.length
  let vs ← w.getObjValAs? (List Json) "views"
  let seats ← seatsFor a (a == "joint")
  let v := (seats.zip vs).map fun (id,x) => x.setObjVal! "seat" (.str id)
  let w := (w.setObjVal! "views" (toJson v)).setObjVal! "audience" (.str a)
  let .accepted q ← intake (w.setObjVal! "authorized" (toJson (a == "joint"))) | throw "实录未通过受理"
  check (exactView q.target s) "授权投影有差异"
  return q.target

def domain (s : State) : Except String Normal := do
  let some n ← normalize Round.program s | throw "缺原始域"
  return n

def singleton (s : State) : Except String State := do
  let [l] := (← domain s).labels | throw "非单值域"
  check (l.mode == .auto) "非自动域"
  step Round.program s l

def arguments (n : Normal) (l : Label) : Except String (List String) := do
  let j := toJson (← Protocol.wireOf n l)
  let arg := Key.fld (Key.fld (Key.fld j "pick") "arg") "choice"
  check (Key.fld arg "name" == .str "事件参数") "不是事件参数"
  arg.getObjValAs? (List String) "args"

def seats := ["0","1","2"]
def people := ["临时工？","职员","教主","男学生","女学生","临时工","异界人"]

structure Site where
  cfg : Json
  parent : State
  boundary : State
  children : List (List State)
  dual : Bool

def site (c : Json) (js : List Json) (dual : Bool) : Except String Site := do
  let s ← Flow.beginGame Round.program Round.extra c
  let p ← play s (js.take 134)
  let q ← singleton p
  let n ← domain q
  let h ← goal c q "joint"
  check (q.log.length == 135 && n.mode == .pick ["J"] &&
    n.dom.card == (if dual then 9 else 3) && groupsOf h p == groupsOf h q &&
    seats.all (fun i => visible q i == visible p i ++ [("事件",["代行者","发生"])]))
    "第 135 步或指派原域不符"
  let mut rows := []
  for (label,k) in n.labels.zipIdx do
    let ids := if dual then [seats[k/3]!,seats[k%3]!] else [seats[k]!]
    check ((← arguments n label) == ids.flatMap (fun i => ["J",i,";"])) s!"指派序号 {k}"
    let mut u ← step Round.program q label
    check (exactView h u) "136 出现直接回执"
    for _ in [:3] do
      u ← singleton u
      check (exactView h u) "137–139 存在可见变化"
    let m ← domain u
    check (u.log.length == 139 && m.dom.card == (if dual then 49 else 7)) "140 原域错误"
    let mut branch := []
    for (l,j) in m.labels.zipIdx do
      let targets := if dual then [people[j/7]!,people[j%7]!] else [people[j]!]
      let pairs := ids.zip targets
      check ((← arguments m l) == pairs.flatMap (fun (i,name) => [i,name,";"])) "原位不符"
      let v ← step Round.program u l
      let counts := seats.map fun i => ids.count i
      check (v.log.length == 140 && groupsOf h v == groupsOf h q ++ [counts]) "联合向量错误"
      for i in seats do
        let receipts := pairs.filterMap fun (who,name) => if who == i then some ("选择",[name]) else none
        check (visible v i == visible q i ++ receipts) s!"实参次序 {k} {j} {i}"
      branch := v :: branch
    rows := branch.reverse :: rows
  return ⟨c,p,q,rows.reverse,dual⟩

def shape (h : Target) (s : State) := Interval.projectAt h s

def exercise (x : Site) (a tag : String) (h : Target) : Except String Json := do
  let p := x.parent
  let q := x.boundary
  let r := shape h q
  let start ← goal x.cfg p a
  let early ← goal x.cfg q a
  check (fits h q && !exactView h p &&
      (exactView h q == (tag == "stop")) && !fits start q) "时点前提"
  let direct := x.children.map fun rows =>
    (rows.zipIdx.filter (fun (s,_) => fits h s)).map Prod.snd
  let expected := tag == "stop" || direct.any (!·.isEmpty)
  let layer := [0,4,5].map fun k => Interval.back h k r
  let zero := [Interval.back start 0 (shape start q),Interval.back early 0 (shape early q),
    Interval.back h 0 {r with pc := .finish "0" []}]
  let deck := Frontier.pump false h 1 (.seed p)
  let selected := deck.ordered.contains q
  check (!deck.failed && deck.ordered.contains p &&
    deck.ordered.length == (if selected then 2 else 1) &&
    (selected || deck.todo.any fun x => x.state == p && x.parked &&
        x.rest.any fun z => z.2.isEmpty)) "原父执行或未访丢失"
  return Json.mkObj [("line",toJson (if x.dual then 99 else 85 : Nat)),
    ("seat",.str a),("target",.str tag),("expected",toJson expected),("selected",toJson selected),
    ("fitsAt140",toJson direct),("R045",toJson layer),("zero",toJson zero)]

def run (xs : Array String) : Except String (List Json) := do
  let (c,l) ← input xs 85
  let (d,r) ← input xs 99
  let x ← site c l false
  let y ← site d r true
  let first ← play x.boundary (l.drop 135)
  let second ← play x.boundary ((((l.toArray.swapIfInBounds 135 143).swapIfInBounds 139 147).toList).drop 135)
  let together ← play y.boundary (r.drop 135)
  check (first.log.length == 158 && second.log.length == 158 && together.log.length == 150) "整串长度错误"
  let mut out := []
  for a in ["joint","0","1","2"] do
    let g ← goal c first a
    let rev ← goal c second a
    let both ← goal d together a
    let stop ← goal c x.boundary a
    check (g.map Joint.View.msgs == rev.map Joint.View.msgs &&
      g.map Joint.View.msgs == both.map Joint.View.msgs &&
      ((g == rev && g == both) == (a != "joint")) &&
      stop == (← goal d y.boundary a)) "同观投影错误"
    for z in [x,y] do
      for (tag,h) in [("order",g),("reverse",rev),("together",both),("stop",stop)] do
        out := (← exercise z a tag h)::out
  return out.reverse

end Audit.ChainInterval

def main : IO Unit := do
  let xs := (← IO.FS.readFile "audit/joint/choice-events.jsonl").splitOn "\n" |>.toArray
  for r in ← IO.ofExcept (Audit.ChainInterval.run xs) do IO.println r.compress
