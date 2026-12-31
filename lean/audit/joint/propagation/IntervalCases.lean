import Protagonist.Protocol

/-! 先从正式输入域、发布和整步重建证据。再对完全相同的父取实际传播余域。
    完整波运行保留未选父和原地址，跨版检查按全态含日志逐项比较。 -/
namespace Audit.Interval
open Lean Rule Rule.Machine Joint

def require (b : Bool) (reason : String) : Except String Unit := do
  unless b do throw reason

def parent (cfg : Json) : Except String State := do
  let mut p ← Flow.beginGame Round.program Round.extra cfg
  for _ in [:32] do
    let some n ← normalize Round.program p | throw "首行过早终止"
    let l::_ := n.page 0 1 | throw "首行缺失"
    p ← step Round.program p l
  return p

def target (cfg : Json) (a : String) (s : State) : Except String Query := do
  let wire ← Protocol.groupedView Round.program s cfg a (a == "joint") s.log.length
  let q := (wire.setObjVal! "audience" (.str a)).setObjVal! "authorized" (toJson (a == "joint"))
  let .accepted t ← intake q | throw s!"{a} 实录未受理"
  require (exactView t.target s) s!"{a} 授权投影不符"
  return t

def action (xs : List String) : Label :=
  ⟨.pick ["J"],[.pair (.key "文本" (if xs.isEmpty then "结束" else "能力"))
    (.many .seq (.key "文本") (xs.map (V.key "文本")))]⟩

def alternatives :=
  [action ["职员","密","都市","职员"],action ["职员","密","都市","都市"],
   action ["男学生","不安","学校","男学生"],action ["男学生","不安","学校","女学生"]]

def panel (xs : List String) : Msg := ("盘面",xs ++ [";"])

def delta :=
  [panel ["实物","职员","密","=","1"],panel ["实物","都市","密","=","1"],
   panel ["实物","男学生","不安","=","1"],panel ["实物","女学生","不安","=","1"]]

def answer (s : State) (n : Normal) (h : Target) :=
  let a := Action.rows h s n []
  let b := a.filter (EffectSupport.keep h s n)
  let full := Frontier.remaining false h s n []
  (b.map (Label.mk n.mode),full)

def asIds (n : Normal) (ls : List Label) : List Nat := ls.map (n.labels.idxOf ·)

def count (a : Frontier.Deck) (s : State) := a.ordered.countP (· == s)

def inventory (a : Frontier.Deck) (expected : List State) :=
  !a.failed && a.ordered.length == expected.length && expected.all (fun s => count a s == 1)

def test (cfg : Json) (s : State) (n : Normal) (a : String) : Except String Json := do
  let base ← target cfg a s
  require (s.log.length == 32 && (a != "0" ||
    (visible s "0").length == 15 && (groupsOf base.target s).isEmpty)) "共同父长度或授权组不符"
  let endLabel := action []
  let ending ← step Round.program s endLabel
  let stop ← target cfg a ending
  require (stop.extendsOld base && visible ending "0" ==
    visible s "0" ++ [panel ["阶段","=","6"]]) "结束后的真实投影"
  let (prefixOld,chosenOld) := answer s n base.target
  let (prefixStop,chosenStop) := answer s n stop.target
  require (prefixOld == alternatives && prefixStop == n.labels) "旧单步域改变"
  let deck := Frontier.Deck.seed s
  let carried := Frontier.pump false base.target 1 deck
  let added := Frontier.pump false stop.target 1 carried.refresh
  let reset := Frontier.pump false stop.target 1 deck
  let mut first := []
  let mut cuts := []
  let mut restored := true
  let mut exactMatch := true
  for (l,msg) in alternatives.zip delta do
    let u ← step Round.program s l
    let some next ← normalize Round.program u | throw "无提交"
    let [auto] := next.labels | throw "提交并非唯一"
    require (next.node.point == 108 && auto.mode == .auto && exactView base.target u) "非静默单值段"
    let v ← step Round.program u auto
    let k ← target cfg a v
    require (k.extendsOld base && !k.extendsOld stop && !stop.extendsOld k &&
      visible v "0" == visible s "0" ++ [msg]) "增量不可作为单独扩展"
    let (previous,out) := answer s n k.target
    require (previous == alternatives) "单步承诺域应为四项"
    first := u :: first
    let append := Frontier.pump false k.target 1 carried.refresh
    let fresh := Frontier.pump false k.target 2 deck
    restored := restored && inventory append (v :: carried.ordered) && inventory fresh [s,u,v]
    exactMatch := exactMatch && out == [l] && (Frontier.remaining false k.target s n [l]).isEmpty
    cuts := (asIds n out)::cuts
  let initialOK := chosenOld == alternatives && inventory carried (s::first) &&
    (carried.todo.any fun x => x.state == s && x.parked && x.rest.any fun r => r.2 == alternatives)
  let nextOK := chosenStop == [endLabel] && inventory added (ending::s::first) &&
    inventory reset [s,ending] && Frontier.remaining false stop.target s n alternatives == [endLabel]
  return Json.mkObj [("audience",.str a),("quiet",toJson (asIds n chosenOld)),
    ("exit",toJson (asIds n chosenStop)),("gains",toJson cuts.reverse),
    ("states",toJson [carried.ordered.length,added.ordered.length,reset.ordered.length]),
    ("passed",toJson (initialOK && nextOK && restored && exactMatch))]

def run (cfg : Json) : Except String (List Json) := do
  let s ← parent cfg
  let some n ← normalize Round.program s | throw "共同父无分支"
  require (n.node.point == 53 && n.labels == action [] :: alternatives) "原始域或顺序不符"
  ["0","1","2","joint"].mapM (test cfg s n)

end Audit.Interval

def main : IO Unit := do
  let .ok (.arr cs) := Lean.Json.parse (← IO.FS.readFile "tests/configs.json") |
    throw (IO.userError "资料格式")
  let some cfg := cs.find? (fun j => Joint.Key.fld j "m" == .str "FS") |
    throw (IO.userError "FS 样本缺失")
  let out ← IO.ofExcept (Audit.Interval.run cfg)
  for r in out do IO.println r.compress
  unless out.all (fun r => Joint.Key.fld r "passed" == Lean.toJson true) do
    throw (IO.userError "跨步排除、保留或换版恢复差异")
