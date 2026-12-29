import Protagonist.StepReuse
import Protagonist.GameKey

namespace Audit.StepCheck
open Lean Rule Machine Joint Joint.StepReuse

#check normalize
#check execute
#check edge
#check Forest.follow
#check Forest.children
#check search
#check Joint.StepReuse.exact_result
#print axioms Joint.StepReuse.exact_result
#check Joint.StepReuse.hit
#print axioms Joint.StepReuse.hit
#check Joint.StepReuse.write
#print axioms Joint.StepReuse.write
#check Joint.StepReuse.trace
#print axioms Joint.StepReuse.trace
#check Joint.StepReuse.after
#print axioms Joint.StepReuse.after
#check Joint.StepReuse.committed
#print axioms Joint.StepReuse.committed
#check Joint.StepReuse.resumed
#print axioms Joint.StepReuse.resumed
#check Joint.StepReuse.once
#print axioms Joint.StepReuse.once
#check Joint.StepReuse.norm_eq
#print axioms Joint.StepReuse.norm_eq
#check Joint.StepReuse.exec_eq
#print axioms Joint.StepReuse.exec_eq
#check Joint.StepReuse.edge_eq
#print axioms Joint.StepReuse.edge_eq
#check Joint.StepReuse.follow_eq
#print axioms Joint.StepReuse.follow_eq
#check Joint.StepReuse.children_eq
#print axioms Joint.StepReuse.children_eq
#check Joint.StepReuse.search_eq
#print axioms Joint.StepReuse.search_eq

def owner : Owner := ⟨1,1,1,1,"0",["0"]⟩

example : seatsFor "joint" false ≠ .ok ["0","1","2"] := by intro h; cases h
example : owner ≠ {owner with rules := 2} := by decide
example : owner ≠ {owner with session := 2} := by decide
example : owner ≠ {owner with seats := ["1"]} := by decide

def plan (i : Nat) (hd : Header) (msgs : List Msg) : Plan owner :=
  ⟨i,i,⟨"0",hd,[⟨"0",msgs,[]⟩],[]⟩,false,rfl,rfl,rfl⟩

def addr (src : Source) (i : Nat) : Address :=
  ⟨src,0,[⟨"单步",i,i,i⟩]⟩

def ensure (b : Bool) (msg : String) : IO Unit := do
  unless b do throw (IO.userError msg)

def pairs {p : Plan owner} (t : Trial p) (k : StepReuse.Key) : IO Unit := do
  for x in [Source.hint,.structured,.raw,.prior] do
    for y in [Source.hint,.structured,.raw,.prior] do
      let (r,u) := request t (addr x 0) k
      let (v,z) := request u (addr y 1) k
      ensure (r.miss && !v.miss && z.newest.map (fun e => e.2.address) ==
        [addr y 1,addr x 0]) "来源或返回槽"

def runChecks : IO Unit := do
  let f ← IO.ofExcept (Json.parse (← IO.FS.readFile "audit/joint/fixtures/same.json"))
  let w := (← IO.ofExcept (f.getObjVal? "config")).compress
  let c ← IO.ofExcept (Json.parse w)
  let aliasW := " " ++ w
  let aliasC ← IO.ofExcept (Json.parse aliasW)
  ensure (gameKey c == gameKey aliasC) "空格写法"
  let labels ← IO.ofExcept (f.getObjValAs? (List Json) "labels")
  let root ← IO.ofExcept (Flow.beginGame Round.program Round.extra c)
  let hd ← IO.ofExcept ((Rule.Protocol.first Round.program root c "0").bind readHeader)
  let t : Trial (plan 1 hd []) := {base := {}}
  let a := addr .hint 0
  let mut s := root
  for input in labels.take 5 do
    let u ← IO.ofExcept (Rule.Protocol.takeStep Round.program s input)
    if s.log.length == 0 || s.log.length == 4 then
      let some n ← IO.ofExcept (normalize Round.program s) | throw (IO.userError "无边")
      let some e := u.log.getLast? | throw (IO.userError "无日志")
      let l := e.label
      let k := StepReuse.Key.exec w s n l
      pairs t (.norm w s)
      pairs t k
      let (r,b) := request t a k
      let got ← IO.ofExcept (show Result State from r.answer.value)
      ensure (got == u) "完整后继"
      if s.log.length == 4 then
        ensure (visible s "0" == visible u "0") "静默后继"
      let hist := record s l [] s.now s.pc
      ensure (lookup b (.exec w hist n l) |>.isNone) "同盘异史执行"
      let raw := Forest.labels false [] s n
      let fast := Forest.labels true [] s n
      ensure (raw == n.labels && fast == nextRows {} [] s n) "快速与原域"
      let changed := {l with mode := if l.mode == .auto then .draw else .auto}
      let diff := {n with discussion := "0" :: n.discussion}
      let bad := {n with binding := .none}
      let wrong := {l with values := [.n 1]}
      for other in [StepReuse.Key.exec aliasW s n l,.exec w s n changed,.exec w s diff l,
          .exec w s n wrong] do
        ensure (lookup b other |>.isNone) "不同执行参数混用"
      let err := StepReuse.Key.exec w s bad wrong
      let (rr,bb) := request b a err
      let (ss,_) := request bb a err
      let .error msg := (show Result State from ss.answer.value)
        | throw (IO.userError "执行错误丢失")
      ensure (rr.miss && !ss.miss && msg == "输入形状") "错误复用"
      let q := plan 2 hd (visible u "0")
      ensure (q.query.extendsOld (plan 1 hd []).query) "同授权追加"
      let saved := resume b q
      ensure (!(request saved (addr .prior 1) k).1.miss) "提交未保留"
      let z := (request saved a err).2
      let retry : Trial q := {base := discard z}
      ensure ((request retry a err).1.miss && !(request retry a k).1.miss) "撤销污染"
    s := u
  ensure (s.log.length == 5) "样本过短"
  let done : State := ⟨[],.finish "0" [],[]⟩
  let x := record done ⟨.auto,[]⟩ [] [] done.pc
  let y := record done ⟨.draw,[]⟩ [] [] done.pc
  ensure (hash (StepReuse.Key.norm w x) == hash (StepReuse.Key.norm w y)) "碰撞前提"
  let (r,b) := request t a (.norm w x)
  let (v,d) := request b a (.norm w x)
  let .ok none := (show Result (Option Normal) from v.answer.value)
    | throw (IO.userError "终局空值")
  ensure (r.miss && !v.miss && d.newest.length == 2) "重复槽"
  for other in [y,done,{x with pc := .finish "1" []}] do
    ensure (lookup d (.norm w other) |>.isNone) "日志或控制混用"
  let frame : Control.Frame := ⟨"",[]⟩
  let broken := {done with pc := .live (.resume frame frame) []}
  let (bad,z) := request d a (.norm w broken)
  let (again,_) := request z a (.norm w broken)
  let .error msg := (show Result (Option Normal) from again.answer.value)
    | throw (IO.userError "正规化错误丢失")
  ensure (bad.miss && !again.miss && msg == "调用未返回") "正规化错误"
  IO.println "正式首步、静默步、全部有序来源配对、异键、重复槽、错误、空值与撤销通过"

#eval runChecks
end Audit.StepCheck

