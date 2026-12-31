import Protagonist.Protocol

/-! 203 的时序差异。按同版正向记录逐步重放，在原 H/F 页比较真槽、后盘伪报和窗口反例。
    本文件独立于受测的身份盘选择函数，可同样链接到修订前的生产对象。 -/
namespace Audit.ReviewDisclosure
open Lean Rule Rule.Machine Joint

def check (ok : Bool) (why : String) : IO Unit := unless ok do throw (IO.userError why)

def turn (i : Nat) (hint : Bool) :=
  if hint then 3*i else 3*(i*(i+1)/2+i)+1

theorem closed (i : Nat) : i * (i+1) / 2 = tri i := by
  suffices ∀ k, k * (k+1) = 2 * tri k from by rw [this i]; omega
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_mul, Nat.mul_add k (k+1) 1, ih, tri]
    omega

/-- 两个原页的共同子调用。H 与 F 编址都精确到 turn，
    不将二次增长的对角地址递归解码后再执行同一次选择。 -/
theorem original_call (q : Query) (o : Origin) (i : Nat) (hint : Bool) :
    let a := turn i hint
    Session.pickSlot q ⟨o,a⟩ (Session.originalAddress a) =
      Session.candidate q ⟨o,a⟩ (Session.originalAddress a) 0 i := by
  cases hint
  · have e := fair ⟨0,i⟩
    simp only [Nat.zero_add] at e
    simp only [turn, Bool.false_eq_true, ↓reduceIte, Session.pickSlot, closed]
    rw [show (3*(tri i+i)+1)/3 = tri i+i by omega, e,
        show (3*(tri i+i)+1)%3 = 1 by omega]
    rfl
  · simp only [turn, ↓reduceIte, Session.pickSlot]
    rw [show 3*i/3 = i by omega, show 3*i%3 = 0 by omega]
    rfl

def xs := ["AHR.R10","AHR.R11"]
def days : Make.Calendar := [(1,"遗言","","AHR.E10","临时工"), (2,"次元转换","","AHR.E6","职员")]

def findIndex {α} (f : Family α) (test : α → Bool) : Option Nat :=
  (List.range f.size).find? fun i => (f.get i).any test

structure Site where
  pos : Nat
  offset : Nat
  stride : Nat
  index : Nat
  j : Json

/-- 以实录的姓名、角色、日历、来源写法和两个顺序反求本次原下标。 -/
def locate (s : Session) (conf : Json) : IO Site := do
  let people := Key.items (Key.fld conf "roster")
  let names ← IO.ofExcept (people.mapM (·.getObjValAs? String "name"))
  let roles := people.map fun a => (Key.fld a "name",Key.fld (Key.fld a "role") "front")
  let ts := s.plan.panels 0
  let some (t,u) := ts.zipIdx.find? fun (t,_) =>
    t.input.p.y == "AHR.R5" && t.input.p.x == xs && t.input.names.length == names.length
    | throw (IO.userError "缺剧本结构")
  let g := t.input
  let choices := Matching.assignments g.graph g.stock true
  let some i := findIndex choices fun vals => ((g.sorted.map Prod.fst).zip vals).all fun (a,r) =>
    roles.contains (.str a,.str r.front) | throw (IO.userError "角色分配无值")
  let some vals := choices.get i | throw (IO.userError "角色轴无值")
  let ds := CastStage.calendar s.plan.seed g
  let some j := findIndex ds (· == days) | throw (IO.userError "日历轴无值")
  let labels := Make.labels g.stock vals
  let some k := findIndex labels fun row => row.all (·.sources.isEmpty)
    | throw (IO.userError "无该来源写法")
  let order := (Family.permutations [1,2]).prod (Family.permutations g.names)
  let some l := findIndex order (· == ([1,2],names)) | throw (IO.userError "无该卡序")
  check ((CastStage.outside g).size == 1 && (Make.extras s.plan.seed g.roster g.p 0).size == 1) "意外附参"
  let offset := i + choices.size * (j + ds.size * (k + labels.size * l))
  let index := u + ts.length * offset
  let some cfg := s.initial.get index | throw (IO.userError "原位为空")
  check (t.candidates.get offset == some cfg) "原位逆算不符"
  check (Key.fld cfg "roster" == .arr people.toArray &&
    Key.fld cfg "calendar" == Key.fld conf "calendar") "来源、槽或日历错位"
  return ⟨u,offset,ts.length,index,cfg⟩

def call (q : Query) (s : Session) (site : Site) (hint : Bool) : IO Bool := do
  let u := turn site.index hint
  match Session.candidate q ⟨s.origin,u⟩ (Session.originalAddress u) 0 site.index with
  | .empty => throw (IO.userError "合法原位消失")
  | .defer x =>
    check (x.page.turn == u && x.page.origin.version == s.version) "暂缓项错位"
    return false
  | .ticket k =>
    check (k.fast && k.w == site.j.compress && k.depth == q.budget 0 &&
      decide (k.address = Session.originalAddress u)) "票据错位"
    return true

structure Saved where
  before : State
  post : State
  after : State

def trace (row conf : Json) : IO Saved := do
  let mut s ← IO.ofExcept (Flow.beginGame Round.program Round.extra conf)
  let labels := Key.items (Key.fld row "expanded")
  check (labels.length == 144) "原史长度变化"
  let mut u := s
  let mut v := s
  for label in labels do
    let some n ← IO.ofExcept (normalize Round.program s) | throw (IO.userError "提前结束")
    if s.log.length == 140 then
      check (n.node.point == 203) "控制点错误"
      u := s
    let l ← IO.ofExcept (Rule.Protocol.parseLabel n label)
    s ← IO.ofExcept (step Round.program s l)
    if s.log.length == 141 then
      let some e := s.log.getLast? | throw (IO.userError "未提交")
      check (toJson e.messages == Key.fld row "messages") "同批消息与正向实录不一致"
      v := s
  return ⟨u,v,s⟩

def query (cfg : Json) (s : State) (a : String) : IO Json := do
  let j ← IO.ofExcept <| Rule.Protocol.groupedView Round.program s cfg a (a == "joint") s.log.length
  return (j.setObjVal! "audience" (.str a)).setObjVal! "authorized" (toJson (a == "joint"))

def accept (j : Json) : IO Query := do
  let .accepted q ← IO.ofExcept <| intake j | throw (IO.userError "观察未受理")
  return q

def change (j : Json) (f : Msg → Msg → Msg → List Msg) : IO Query := do
  let views : List Json ← IO.ofExcept (j.getObjValAs? _ "views")
  let updated ← views.mapM fun v => do
    let ms : List Msg ← IO.ofExcept (v.getObjValAs? _ "messages")
    let reveal :: delta :: batch :: prev := ms.reverse | throw (IO.userError "缺末组")
    check (batch == ("同时",["盘面","揭示"]) && delta.1 == "盘面" && reveal.1 == "揭示") "末组错误"
    return v.setObjVal! "messages" (toJson (prev.reverse ++ f batch delta reveal))
  accept (j.setObjVal! "views" (toJson updated))

def compare (row : Json) (old : Bool) (aud : String) (cfg : Json) (w : Saved) : IO Unit := do
  let name ← IO.ofExcept (row.getObjValAs? String "name")
  let used := name != "other"
  let b ← accept (← query cfg w.before aud)
  let msg ← query cfg w.post aud
  let q ← accept msg
  check (exactView b.target w.before && exactView q.target w.post && q.extendsOld b) "原始停点不符"
  let s ← IO.ofExcept (Session.start q 1 [])
  let site ← locate s cfg
  let raw ← IO.ofExcept (Json.parse site.j.compress)
  let root ← IO.ofExcept (Flow.beginGame Round.program Round.extra raw)
  let actual ← IO.ofExcept (replay Round.program root (w.post.log.map Event.label))
  check (q.agrees raw root && exactView q.target actual) "合法原地址与实录投影不符"
  let forge ← change msg fun u d _ => [u,d,("揭示",["临时工？","杀人狂"])]
  let gap ← change msg fun _ d r => [d,r]
  let reverse ← change msg fun u d r => [d,u,r]
  let follow ← change msg fun u d r => [u,d,("跟随",["大人物"]),r]
  let noise ← change msg fun u d r => [u,d,("无现象",["插入"]),r]
  let wrong ← change msg fun u d r => [("同时",u.2.reverse),d,r]
  let other ← change msg fun u _ r => [u,("盘面",["实物","职员","友","=","2",";"]),r]
  let amount ← change msg fun u _ r => [u,("盘面",["实物","临时工？","友","=","1",";"]),r]
  let clip ← change msg fun u d _ => [u,d]
  let mut results := #[]
  for (k,t,goal) in [("before",b,true),("actual",q,!old || !used),("forged",forge,old && used),
      ("missing",gap,!used),("reversed",reverse,!used),("follow",follow,!old || !used),
      ("inserted",noise,!used),("wrongMarker",wrong,!used),("other",other,true),
      ("one",amount,false),("clipped",clip,true)] do
    let h ← call t s site true
    let f ← call t s site false
    check (h == goal && f == goal) s!"{name} {aud} {k} H={h} F={f} 预期 {goal}"
    check (exactView t.target actual == (k == "actual" || (k == "other" && !used))) s!"整史误判 {k}"
    results := results.push (k,toJson [h,f])
  IO.println (Json.mkObj [("name",.str name),("seat",.str aud),("legacy",toJson old),
    ("index",toJson site.index),("panel",toJson site.pos),("width",toJson site.stride),
    ("offset",toJson site.offset),("H",toJson (turn site.index true)),("F",toJson (turn site.index false)),
    ("tests",Json.mkObj results.toList)]).compress
  (← IO.getStdout).flush

def run (args : List String) : IO Unit := do
  let js ← IO.ofExcept (Json.parse (← IO.FS.readFile "audit/joint/propagation/ReviewDisclosure.json"))
  for row in Key.items js do
    let some req := (Key.items (Key.fld row "requests")).head? | throw (IO.userError "无请求")
    let conf := Key.fld req "config"
    let w ← trace row conf
    for a in ["0","1","2","joint"] do
      if !args.contains "quick" || a == "joint" then compare row (args.contains "old") a conf w

end Audit.ReviewDisclosure

def main (args : List String) : IO Unit := Audit.ReviewDisclosure.run args
