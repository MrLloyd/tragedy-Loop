import Protagonist.Protocol

/-! LL.R2 两种读时的真实 H 与 F 原位。每次用同一组完整原标签及授权前缀。 -/
namespace Audit.ReviewRepeat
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

def xs := ["LL.R7","LL.R12"]
def days (second : Bool) : Make.Calendar :=
  [(1,if second then "希望之光" else "绝望之暗","",if second then "LL.E5" else "LL.E7","医生"),
   (2,"医院事故","","LL.E3","教主")]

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
    t.input.p.y == "LL.R2" && t.input.p.x == xs && t.input.names.length == names.length
    | throw (IO.userError "缺剧本结构")
  let g := t.input
  let choices := Matching.assignments g.graph g.stock true
  let some i := findIndex choices fun vals => ((g.sorted.map Prod.fst).zip vals).all fun (a,r) =>
    roles.contains (.str a,.str r.front) && (r.front != "不安定因子" ||
      r.sources == [(if a == "男学生" then "LL.R2" else "LL.R7",1)]) | throw (IO.userError "角色分配无值")
  let some vals := choices.get i | throw (IO.userError "角色轴无值")
  let ds := CastStage.calendar s.plan.seed g
  let some j := findIndex ds (· == days (names.length == 5)) | throw (IO.userError "日历轴无值")
  let labels := Make.labels g.stock vals
  let some k := findIndex labels fun row => row.all fun v =>
      v.sources.isEmpty == (v.front != "不安定因子")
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

def query (cfg : Json) (s : State) (a : String) : IO Json := do
  let j ← IO.ofExcept <| Rule.Protocol.groupedView Round.program s cfg a (a == "joint") s.log.length
  return (j.setObjVal! "audience" (.str a)).setObjVal! "authorized" (toJson (a == "joint"))

def accept (j : Json) : IO Query := do
  let .accepted q ← IO.ofExcept <| intake j | throw (IO.userError "观察未受理")
  return q

open Joint.ModuleSupport

def run (args : List String) : IO Unit := do
  let js ← IO.ofExcept (Json.parse (← IO.FS.readFile (args.headD "")))
  for row in Key.items js do
    let conf := Key.fld row "config"
    let second ← IO.ofExcept (row.getObjValAs? Bool "second")
    let mut state ← IO.ofExcept (Flow.beginGame Round.program Round.extra conf)
    for label in Key.items (Key.fld row "labels") do
      let some n ← IO.ofExcept (normalize Round.program state) | throw (IO.userError "提前结束")
      let l ← IO.ofExcept (Rule.Protocol.parseLabel n label)
      state ← IO.ofExcept (step Round.program state l)
      let cut := state.log.length
      if !(if second then [89,91,94,95,97] else [89,90,91,93]).contains cut then continue
      for a in ["0","1","2","joint"] do
        let q ← accept (← query conf state a)
        check (exactView q.target state) "投影错位"
        let s ← IO.ofExcept (Session.start q 1 [])
        let site ← locate s conf
        let raw ← IO.ofExcept (Json.parse site.j.compress)
        let root ← IO.ofExcept (Flow.beginGame Round.program Round.extra raw)
        let actual ← IO.ofExcept (replay Round.program root (state.log.map Event.label))
        check (q.agrees raw root && exactView q.target actual) "原位重放不一致"
        let some e := (ModuleSupport.prepare q).events.getLast? | throw (IO.userError "缺事件")
        let plots := e.body.map fun r => (r.kind, r.prior.areaPlot "LL.R2" "医院")
        let threshold := if second then 95 else 91
        check (e.code == "医院事故" && e.announced &&
          e.start.prior.areaPlot "LL.R2" "医院" == (if second then 1 else 2) &&
          e.has "主人公死亡" == decide (threshold ≤ cut)) "公告或主死时点不符"
        if cut == threshold then
          check (plots == if second then [("盘面",1),("主人公死亡",2)]
            else [("同时",2),("盘面",2),("主人公死亡",1)]) s!"左盘不符 {repr plots}"
        let h ← call q s site true
        let f ← call q s site false
        check (h && f) s!"真解丢失 {second} {a} {cut}"
        IO.println (Json.mkObj [("second",toJson second),("seat",.str a),("cut",toJson cut),
          ("index",toJson site.index),("width",toJson site.stride),("panel",toJson site.pos),
          ("offset",toJson site.offset),("H",toJson (turn site.index true)),
          ("F",toJson (turn site.index false)),("plots",toJson plots),("kept",toJson [h,f])]).compress
        (← IO.getStdout).flush

end Audit.ReviewRepeat

def main (args : List String) : IO Unit := Audit.ReviewRepeat.run args
