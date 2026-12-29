import Protagonist.StepTraversal

namespace Audit.TraversalCheck
open Lean Rule Machine Joint Joint.StepReuse Joint.StepReuse.Traversal

#check prompt
#check trees
#check Traversal.first
#check allRows
#check hint_eq
#check full_eq
#check hint_chain
#check full_chain
#print axioms hint_eq
#print axioms full_eq
#print axioms hint_chain
#print axioms full_chain
#print axioms Calls.extend
#print axioms bounded

def owner : Owner := ⟨1,1,1,1,"0",["0"]⟩

def plan (hd : Header) (s : State) : Plan owner :=
  let counts := groupColumn (Rule.Protocol.choiceGroups ["0"] s.log) 0
  ⟨1,1,⟨"0",hd,[⟨"0",visible s "0",counts⟩],[]⟩,false,rfl,rfl,rfl⟩

def ensure (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

def reportSame (a b : Report) : Bool :=
  a.hit == b.hit && a.failed == b.failed && toJson a.counts == toJson b.counts

def forestSame (a b : Forest) : Bool :=
  a.states == b.states && a.steps == b.steps && a.cuts == b.cuts && a.failed == b.failed

def rows {p : Plan owner} (t : Trial p) (w : String) (s : State) (n : Normal)
    (l : Label) : IO Unit := do
  let bad := {l with values := [.n 1,.n 2,.n 3,.n 4,.n 5]}
  let g := fun z : Result State => match z with
    | .error _ => ({failed := true} : Forest)
    | .ok x => {states := [x],steps := 1}
  let f := fun j => g (execute Round.program s n j)
  let b := allRows f (fun j a u =>
    Traversal.map (fun _ => original (.exec w s n j))
      (ask u a (.exec w s n j)) g) ⟨.raw,8,[]⟩ 0 t [l,bad,l]
  let r := b.val.value
  ensure (forestSame r (Forest.collect f [l,bad,l]) && r.steps == 2 && r.failed &&
    r.states.length == 2) "重复与错误"
  ensure (b.val.trial.newest.map (fun e => (e.2.address.path,e.2.miss)) ==
    [([⟨"follow",0,2,0⟩],false),([⟨"follow",1,1,1⟩],true),([⟨"follow",2,0,2⟩],true)])
    "右折票序"
  let distinct := {s with log := [] , pc := .finish "0" []}
  let order := fun j => if j == l then s else distinct
  let ordered := allRows (fun j => ({states := [order j]} : Forest))
    (fun j _ u => Traversal.done u ({states := [order j]} : Forest))
    ⟨.raw,2,[]⟩ 0 t [bad,l]
  ensure (ordered.val.value.states == [distinct,s] && distinct != s) "返回应左接右"
  let h := fun z : Result State => match z with
    | .error _ => ({failed := true} : Report)
    | .ok x => {hit := some x}
  for ls in [[l,bad],[bad,l]] do
    let v := Traversal.first (fun j => h (execute Round.program s n j)) (fun j a u =>
      Traversal.map (fun _ => original (.exec w s n j))
        (ask u a (.exec w s n j)) h) ⟨.hint,3,[]⟩ 0 t ls
    ensure (v.val.value.hit.isSome && v.val.value.failed == (ls.head? == some bad) &&
      v.val.trial.newest.length == (if ls.head? == some bad then 2 else 1)) "首中短路"

def check : IO Unit := do
  let f ← IO.ofExcept (Json.parse (← IO.FS.readFile "audit/joint/fixtures/same.json"))
  let w := (← IO.ofExcept (f.getObjVal? "config")).compress
  let c ← IO.ofExcept (Json.parse w)
  let labels ← IO.ofExcept (f.getObjValAs? (List Json) "labels")
  let root ← IO.ofExcept (Flow.beginGame Round.program Round.extra c)
  let hd ← IO.ofExcept ((Rule.Protocol.first Round.program root c "0").bind readHeader)
  let mut s := root
  for input in labels.take 4 do
    s ← IO.ofExcept (Rule.Protocol.takeStep Round.program s input)
  let t : Trial (plan hd s) := {base := {}}
  let target := (plan hd s).query.target
  let some n ← IO.ofExcept (normalize Round.program root) | throw (IO.userError "无边")
  let u ← IO.ofExcept (Rule.Protocol.takeStep Round.program root labels[0]!)
  let some e := u.log.getLast? | throw (IO.userError "无日志")
  rows t w root n e.label
  for d in [0,2,4] do
    let a := (hint w root d t 0).val
    ensure (reportSame a.value (search {} target root d)) "提示"
    if d == 0 then ensure a.trial.newest.isEmpty "零深"
    if d == 4 then
      ensure (a.value.hit.isSome && a.trial.newest.any (fun j => j.2.address.path.length > 2))
        "深层提示"
    let b := (full w root d a.trial (.structured 1)).val
    let z := (full w root d b.trial (.raw 2)).val
    let y := (full w root d z.trial (.prior 7)).val
    ensure (forestSame b.value (forest true target root d) &&
      forestSame z.value (forest false target root d) && forestSame b.value y.value) "三路森林"
    let added := y.trial.newest.take (y.trial.newest.length - z.trial.newest.length)
    ensure (added.all fun j => !j.2.miss && j.2.address.source == .prior &&
      j.2.address.position == 7) "旧项绝对位置与命中"
    if d > 0 then ensure (!added.isEmpty && added.any (fun j => j.2.address.path.length > 2)) "深层森林"
  let cached := (full w root 1 t (.structured 1)).val.trial
  let aliasRun := (full (" " ++ w) root 1 cached (.raw 2)).val
  let extra := aliasRun.trial.newest.take (aliasRun.trial.newest.length - cached.newest.length)
  ensure (!extra.isEmpty && extra.all (fun j => j.2.miss)) "同制作异原串"
  let early : Trial (plan hd root) := {base := {}}
  let cut := (full w s 1 early (.prior 9)).val
  let skip := (hint w s 1 early 6).val
  ensure (cut.value.cuts == 1 && cut.trial.newest.isEmpty &&
    skip.trial.newest.isEmpty && skip.value.hit.isNone) "失配不得请求"
  let stop := (hint w s 2 t 3).val
  ensure (stop.value.hit == some s && stop.trial.newest.isEmpty) "空尾首中"
  let tail := (full w s 1 t (.raw 5)).val
  ensure (tail.value.states.head? == some s && tail.value.states.length > 1 &&
    forestSame tail.value (forest false target s 1)) "静默尾"
  let terminal : State := ⟨[],.finish "0" [],[]⟩
  let frame : Control.Frame := ⟨"",[]⟩
  let broken := {terminal with pc := .live (.resume frame frame) []}
  let err := (full w broken 1 t (.raw 8)).val
  ensure (err.value.failed && err.trial.newest.length == 1) "正规化错误"
  let endRun := (full w terminal 1 t (.raw 8)).val
  ensure (!endRun.value.failed && endRun.value.steps == 0 &&
    endRun.trial.newest.length == 1) "无边"
  IO.println "递归、票序、短路、空尾、静默和错误通过"

#eval check
end Audit.TraversalCheck
