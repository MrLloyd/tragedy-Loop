import Protagonist.Protocol

/-! 实际原始 LL 整步域与先查第 140 步、再决定是否执行第 139 步的比较。 -/
namespace Audit.ChoiceInterval
open Lean Rule Rule.Machine Joint

def check (b : Bool) (why : String) : Except String Unit := do
  unless b do throw why

def read (xs : Array String) (line : Nat) : Except String (Json × List Json) := do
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
  let .accepted q ← intake (w.setObjVal! "authorized" (toJson (a == "joint"))) | throw "授权实录不受理"
  check (exactView q.target s) "实录投影差异"
  return q.target

structure Site where
  cfg : Json
  p : State
  n : Normal
  q : State
  m : Normal
  tailState : State
  rows : List State
  dual : Bool

def names := ["临时工？","职员","教主","男学生","女学生","临时工","异界人"]

def site (c : Json) (xs : List Json) (dual : Bool) : Except String Site := do
  let s ← Flow.beginGame Round.program Round.extra c
  let p ← play s (xs.take 138)
  let some n ← normalize Round.program p | throw "缺第 139 步"
  let [l] := n.labels | throw "非唯一自动分支"
  let q ← step Round.program p l
  let some m ← normalize Round.program q | throw "缺第 140 步"
  let last ← play q (xs.drop 139)
  check (l.mode == .auto && q.log.length == 139 && m.dom.card == (if dual then 49 else 7)
    && last.log.length == (if dual then 150 else 158)) "时点或正式原域不符"
  let a ← goal c p "joint"
  check (a.map (·.msgs.length) == [54,54,55] && exactView a q &&
    groupsOf a p == [[1,0,0],[0,1,0],[0,0,1]]) "共同静默前缀不符"
  let mut rows := []
  for (label,k) in m.labels.zipIdx do
    let u ← step Round.program q label
    let item := fun j => ("选择",[names[j]!])
    let i := if dual then k / 7 else k
    check (visible u "0" == visible q "0" ++ [item i] &&
      visible u "1" == visible q "1" ++ (if dual then [item (k%7)] else []) &&
      visible u "2" == visible q "2" &&
      groupsOf a u == groupsOf a q ++ [if dual then [1,1,0] else [1,0,0]])
      s!"回执或组投影不符 {k}"
    rows := u::rows
  check (rows.length == m.dom.card) "没有逐原值读取"
  return ⟨c,p,n,q,m,last,rows.reverse,dual⟩

def exercise (z : Site) (a : String) (kind : String) (h : Target) : Except String Json := do
  check (fits h z.p && fits h z.q) "139 之前本应相容"
  let f := (z.rows.zipIdx.filter fun (u,_) => fits h u).map Prod.snd
  let need := exactView h z.q || !f.isEmpty
  let before := (Action.rows h z.p z.n []).filter (EffectSupport.keep h z.p z.n)
  check (before == z.n.labels.map Label.values) "父单步与实际原域不同"
  let picked := Frontier.remaining false h z.p z.n []
  let fast := Frontier.remaining true h z.p z.n []
  let consumed := Frontier.remaining false h z.p z.n z.n.labels
  let deck := Frontier.pump false h 1 (.seed z.p)
  let selected := !picked.isEmpty
  check (picked == fast && consumed.isEmpty && !deck.failed &&
    deck.ordered.contains z.p && deck.ordered.contains z.q == selected &&
    (selected || deck.todo.any fun x =>
      x.state == z.p && x.parked && x.rest.any (fun r => r.2.isEmpty))) "对应执行和未访恢复差异"
  return Json.mkObj [("line",toJson (if z.dual then 99 else 85 : Nat)),
    ("seat",.str a),("target",.str kind),("raw",toJson z.m.dom.card),
    ("next",toJson f),("stop",toJson (exactView h z.q)),
    ("expected",toJson need),("selected",toJson selected)]

def run (xs : Array String) : Except String (List Json) := do
  let (c,l) ← read xs 85
  let (d,r) ← read xs 99
  let x ← site c l false
  let y ← site d r true
  let v ← play (← Flow.beginGame Round.program Round.extra c)
    (((l.toArray.swapIfInBounds 135 143).swapIfInBounds 139 147).toList)
  check (v.log.length == 158) "反序重放失败"
  let mut out := []
  for a in ["joint","0","1","2"] do
    let g ← goal c x.tailState a
    let rev ← goal c v a
    let both ← goal d y.tailState a
    check (g.map Joint.View.msgs == rev.map Joint.View.msgs &&
      g.map Joint.View.msgs == both.map Joint.View.msgs &&
      ((g == rev && g == both) == (a != "joint"))) "逐席同观与联合组序未区分"
    for z in [x,y] do
      let some u := z.rows.getLast? | throw "缺末行"
      for (tag,h) in [("order",g),("reverse",rev),("together",both),
          ("stop",← goal z.cfg z.q a),("last",← goal z.cfg u a)] do
        out := (← exercise z a tag h)::out
      if a == "joint" then
        let invalid := (if z.dual then both else g).map fun t =>
          {t with msgs := t.msgs.map (fun m => if m == ("选择",["女学生"]) then ("选择",["医生"]) else m)}
        out := (← exercise z a "missing" invalid)::out
  return out.reverse

end Audit.ChoiceInterval

def main : IO Unit := do
  let xs := (← IO.FS.readFile "audit/joint/choice-events.jsonl").splitOn "\n" |>.toArray
  for result in ← IO.ofExcept (Audit.ChoiceInterval.run xs) do IO.println result.compress
