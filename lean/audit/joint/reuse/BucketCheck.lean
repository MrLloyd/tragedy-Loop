import Protagonist.Protocol

namespace Audit.Bucket
open Rule Machine Joint.StepReuse

#synth LawfulBEq Key
theorem fullKey (x y : Key) : (x == y) = true ↔ x = y := beq_iff_eq
#print axioms fullKey
#check Std.DHashMap.get?_insert
#print axioms Std.DHashMap.get?_insert
#print axioms Std.DHashMap.get?_empty
#print axioms Std.DHashMap.mem_toList_iff_get?_eq_some
#print axioms Joint.StepReuse.instHashableKey

variable {o : Owner} {b : Bool} {p : Scope o b} {t u : Trial p}

structure Related (t u : Trial p) : Prop where
  base : ∀ k, t.base.get? k = u.base.get? k
  delta : ∀ k, t.delta.get? k = u.delta.get? k
  tickets : t.newest = u.newest

theorem read_eq (h : Related t u) (k : Key) : lookup t k = lookup u k := by
  simp only [lookup, h.delta, h.base]

theorem step (h : Related t u) (a : Address) (k : Key) :
    (request t a k).1 = (request u a k).1 ∧
    Related (request t a k).2 (request u a k).2 := by
  simp only [request, read_eq h k]
  cases lookup u k with
  | some v => exact ⟨rfl, h.base, h.delta, by simp [h.tickets]⟩
  | none =>
    refine ⟨rfl, h.base, ?_, by simp [h.tickets]⟩
    intro j
    simp only [Std.DHashMap.get?_insert, h.delta]

theorem observation (h : Related t u) (a : Address) (k j : Key) :
    (request t a k).1.answer.value = (request u a k).1.answer.value ∧
    (request t a k).1.miss = (request u a k).1.miss ∧
    lookup (request t a k).2 j = lookup (request u a k).2 j := by
  rw [afterScope, afterScope, (step h a k).1, read_eq h j]
  exact ⟨rfl,rfl,rfl⟩

-- 保留原顺序和每一处重复请求。newest 按逆序保存全部依赖票。
def replay (t : Trial p) (xs : List (Address × Key)) : Trial p :=
  xs.foldl (fun v x => (request v x.1 x.2).2) t

theorem sequence_eq (h : Related t u) (xs : List (Address × Key)) :
    Related (replay t xs) (replay u xs) := by
  induction xs generalizing t u with
  | nil => exact h
  | cons x xs ih => exact ih (step h x.1 x.2).2

theorem restart (h : Related t u) (q : Scope o b) :
    Related (resume t q) (resume u q) := by
  refine ⟨?_, fun _ => rfl, rfl⟩
  intro k
  exact (committedScope t k).trans ((read_eq h k).trans (committedScope u k).symm)

#check step
#print axioms step
#check observation
#print axioms observation
#check sequence_eq
#print axioms sequence_eq
#check restart
#print axioms restart
#check afterScope
#print axioms afterScope
#check committedScope
#print axioms committedScope
#check resumedScope
#print axioms resumedScope
#check onceScope
#print axioms onceScope
#check Traversal.boundedScope
#print axioms Traversal.boundedScope
#check Traversal.hint_eq
#print axioms Traversal.hint_eq
#check Traversal.full_eq
#print axioms Traversal.full_eq
#check Joint.Session.run_strip
#print axioms Joint.Session.run_strip

#check Joint.Session.visit_eq
#print axioms Joint.Session.visit_eq
#check Joint.Session.priorItem_eq
#print axioms Joint.Session.priorItem_eq
#check Joint.Session.workItem_eq
#print axioms Joint.Session.workItem_eq
#check Joint.Session.one_strip
#print axioms Joint.Session.one_strip
#check Joint.Session.advance_strip
#print axioms Joint.Session.advance_strip

private def requireOk (x : Bool) (why : String) : IO Unit := do
  unless x do throw (IO.userError why)

private def collision (t : Trial p) (i j : Key) : IO Unit := do
  requireOk (hash i == hash j && i != j) "碰撞前提"
  let a : Address := ⟨.raw,0,[]⟩
  let c : Address := ⟨.raw,1,[]⟩
  let (r,v) := request t a i
  requireOk (r.miss && (lookup v j).isNone) "异键误中"
  let (s,w) := request v a j
  let (z,y) := request w c i
  requireOk (s.miss && !z.miss && (lookup y j).isSome &&
    y.newest.map (fun e => e.2.address) == [c,a,a]) "覆盖或位置丢失"

open Lean in
def checkBuckets : IO Unit := do
  let f ← IO.ofExcept (Json.parse (← IO.FS.readFile "audit/joint/fixtures/same.json"))
  let cfg ← IO.ofExcept (f.getObjVal? "config")
  let root ← IO.ofExcept (Flow.beginGame Round.program Round.extra cfg)
  let hd ← IO.ofExcept ((Rule.Protocol.first Round.program root cfg "0").bind Joint.readHeader)
  let owner : Owner := ⟨1,1,1,1,"0",["0"]⟩
  let plan : Plan owner := ⟨1,1,⟨"0",hd,[⟨"0",[],[]⟩],[]⟩,false,rfl,rfl,rfl⟩
  let t : Trial plan := {base := {}}
  let done : State := ⟨[],.finish "0" [],[]⟩
  let ev : V → Event := fun v => ⟨⟨.auto,[v]⟩,[],[],done.pc⟩
  let x := ev (.n 1)
  let y := ev (.n 2)
  let norm := fun es => Key.norm "" {done with log := es}
  for m in [Message.mk ["0"] "未知" [],⟨["1"],"未知",[]⟩] do
    collision t (norm [x]) (norm [{x with messages := [m]}])
  collision t (norm [x]) (norm [{x with after := [("a",.n 0)]}])
  collision t (norm [x]) (norm [{x with next := .finish "1" []}])
  let i := norm [x,y,x]
  let j := norm [y,x,x]
  let a : Address := ⟨.raw,0,[]⟩
  requireOk (hash i != hash j && (lookup (request t a i).2 j).isNone) "日志顺序"
  -- 以消息构造大量同桶异键，扩容后反序复查并检验提交。
  let keys := (List.range 64).map fun z =>
    norm [{x with messages := [⟨["0"],"编号",[toString z]⟩]}]
  let mut trial := t
  for key in keys do
    let (ticket,next) := request trial a key
    requireOk (ticket.miss && hash key == hash (norm [x])) "同桶插入"
    trial := next
  let saved := resume trial plan
  for key in keys.reverse do
    requireOk (!(request saved a key).1.miss) "提交漏项"
  requireOk ((lookup saved (norm [x])).isNone) "缺项误中"
  let frame : Control.Frame := ⟨"",[]⟩
  let bad := Key.norm "" {done with pc := .live (.resume frame frame) []}
  collision t (norm []) bad
  let (r,u) := request t a bad
  let (s,_) := request u a bad
  let .error msg := (show Result (Option Normal) from s.answer.value)
    | throw (IO.userError "故障丢失")
  requireOk (r.miss && !s.miss && msg == "调用未返回") "故障复用"
  let some n ← IO.ofExcept (normalize Round.program root) | throw (IO.userError "无首步")
  let mk := fun (v : V) => Key.exec "" root {n with binding := .none} ⟨.auto,[v]⟩
  collision t (mk (.null .nat)) (mk (.null .bit))
  collision t (mk (.many .seq .nat [])) (mk (.many .bag .nat []))
  collision t (mk (.many .seq .nat [])) (mk (.many .seq .bit []))
  let l : Label := ⟨.pick ["0","1"],[.n 1]⟩
  let m := {n with binding := .none}
  collision t (.exec "" root m l) (.exec "" root m {l with mode := .pick ["1","0"]})
  collision t (.exec "" root m l) (.exec "" root {m with env := ("x",.n 2)::m.env} l)
  let tree := V.pair (.just (.key "类" "名")) (.many .seq .bit [.b true,.b false])
  let bits := mixHash (mixHash 0 (mixHash 1 (hash true))) (mixHash 1 (hash false))
  let k := mixHash (mixHash 2 (hash "类")) (hash "名")
  let d := mixHash (mixHash 3 (mixHash 6 k)) (mixHash 4 bits)
  let b := mixHash 0 (mixHash 0 d)
  requireOk (hash (norm [ev tree]) == hash ((0 : Nat),"",(1 : Nat),b)) "嵌套值"
  requireOk (hash (mk tree) == hash ((1 : Nat),"",(0 : Nat),(0 : UInt64),
    n.node.point,mixHash 0 d)) "执行参数"
  IO.println "同桶异键、完整日志、位置、故障及嵌套值通过"

#eval checkBuckets
end Audit.Bucket
