import Protagonist.Protocol

/-! 真实计划上的医院事故差集。验收侧独立造史并回放原位，
    受测选择器只接收当时授权目标、原计划和原下标。 -/
namespace Audit.HospitalCases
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

structure Sample where
  tag : String
  point : Nat
  cut : Nat
  x : List String
  roles : List (String × String)
  actor : String := "医生"

def btx : Sample :=
  ⟨"甲",301,39,["BTX.R8","BTX.R11"],
    [("医生","时间旅者"),("护士","平民"),("男学生","邪教徒"),("职员","传谣人"),
     ("局外人","关键人物")],"医生"⟩

def mc : Sample :=
  ⟨"愚者",317,44,["MC.R7","MC.R9"],
    [("医生","愚者"),("职员","主谋"),("男学生","亲友"),("女学生","亲友"),
     ("班长","杀人狂")],"医生"⟩

def pairs : List (Sample × Sample) :=
  [(btx,{btx with tag := "改当事人", actor := "护士"}),
   ({btx with point := 311, cut := 41},{btx with
      tag := "交换免死", point := 311, cut := 41
      roles := [("医生","平民"),("护士","时间旅者")] ++ btx.roles.drop 2}),
   ({btx with point := 312, cut := 91},{btx with
      tag := "乙", point := 312, cut := 91
      roles := btx.roles.take 4 ++ [("局外人","杀手")]}),
   (mc,{mc with
      tag := "无愚者", x := ["MC.R11","MC.R9"]
      roles := [("医生","强迫症"),("职员","主谋"),("男学生","亲友"),("女学生","平民"),
                ("班长","杀人狂")]})]

def config : Json :=
  let cs := btx.roles.map fun (a,r) =>
    Json.mkObj [("name",.str a),("sources",.arr #[]),
      ("origin",.str (if a == "职员" then "都市" else if ["医生","护士"].contains a then "医院" else "学校")),
      ("role", Json.mkObj [("front",.str r),("back",.null)])]
  let day := Json.mkObj [("day",toJson 1),("title",.str "医院事故"),("event",.str "BTX.E2"),
    ("actor",.str "医生"),("note",.str ""),("secret",.str "")]
  Json.mkObj [("m",.str "BTX"),("seats",toJson 4),("talk",toJson 0),("special",.str ""),
    ("loops",toJson 2),("days",toJson 1),("calendar",toJson [day]),
    ("d",toJson 0),("title",.str ""),("y",.str "BTX.R3"),("x",toJson btx.x),
    ("roster",toJson cs),("extra",Json.mkObj [])]

def btxPick (n : Normal) (s : State) : Option Label := do
  let .pick [a] := n.mode | (n.page 0 1).head?
  if n.node.wire != "play" then return ← (n.page 0 1).head?
  let wanted := match a with
    | "J" => [("斜向移动","局外人"),("不安+1","医生"),
        (if s.now.lookup "loop" == some (.n 1) then "密谋+2" else "密谋+1","医院")]
    | "0" => [("不安+1","医生")]
    | "1" => [("友好+1","学校")]
    | _ => [("友好+1","神社")]
  (Rule.Space.injections wanted.length wanted).findSome? fun ls => do
    let arg := Protocol.Arg.play (ls.map (·.1,1)) (ls.map Prod.snd)
    let label ← (Protocol.parseLabel n (toJson (Protocol.Wire.pick [a] arg))).toOption
    guard (n.accepts label)
    return label

structure Trace where
  cfg : Json
  states : Array State
  points : Array Nat

def witness (cfg : Json) (len : Nat) (inputs : Option (List Json)) : IO Trace := do
  let mut s ← IO.ofExcept (Flow.beginGame Round.program Round.extra cfg)
  let mut states := #[s]
  let mut points := #[0]
  let mut rest := inputs.getD []
  for i in [:len] do
    let some n ← IO.ofExcept (normalize Round.program s) | throw (IO.userError "过早终局")
    let label ← if inputs.isNone then do
      let some l := btxPick n s | throw (IO.userError s!"BTX 无行 {i}")
      pure l
    else if n.mode == .auto then pure ⟨.auto,[]⟩
    else do
      let l::ls := rest | throw (IO.userError "MC 缺输入")
      rest := ls
      IO.ofExcept (Protocol.parseLabel n l)
    s ← IO.ofExcept (step Round.program s label)
    states := states.push s
    points := points.push n.node.point
  return ⟨cfg,states,points⟩

def Trace.query (p : Trace) (i : Nat) (aud : String) : IO Query := do
  let some s := p.states[i]? | throw (IO.userError s!"休止点 {i}")
  let j ← IO.ofExcept (Protocol.groupedView Round.program s p.cfg aud (aud == "joint") i)
  let body := (j.setObjVal! "audience" (.str aud)).setObjVal! "authorized" (toJson (aud == "joint"))
  let .accepted q ← IO.ofExcept (intake body) | throw (IO.userError "无授权投影")
  check (exactView q.target s) "投影不等"
  return q

def findIndex {α} (f : Family α) (test : α → Bool) : Option Nat :=
  (List.range f.size).find? fun i => (f.get i).any test

structure Site where
  pos : Nat
  offset : Nat
  stride : Nat
  index : Nat
  j : Json

/-- 在原计划的槽、外卡和日历轴上独立找见证。来源写法与两种排列均取原第零格。 -/
def locate (s : Session) (x : Sample) : IO Site := do
  let ts := s.plan.panels 0
  let y := if x.point == 317 then "MC.R5" else "BTX.R3"
  let some (t,u) := ts.zipIdx.find? fun (t,_) =>
    t.input.p.y == y && t.input.p.x == x.x && t.input.names.length == x.roles.length
    | throw (IO.userError s!"缺原板 {x.tag}")
  let g := t.input
  let as := Matching.assignments g.graph g.stock true
  let os := CastStage.outside g
  let ds := CastStage.calendar s.plan.seed g
  let some i := findIndex as fun vals => ((g.sorted.map Prod.fst).zip vals).all fun (a,r) =>
    x.roles.lookup a == some r.front | throw (IO.userError s!"缺普通分配 {x.tag}")
  let some j := findIndex os fun vals => vals.all fun (a,r) => x.roles.lookup a == some r.front
    | throw (IO.userError s!"缺外卡 {x.tag}")
  let some k := findIndex ds fun days => days.any fun (_,_,_,_,a) => a == x.actor
    | throw (IO.userError s!"缺日历 {x.tag}")
  let offset := i + as.size * (j + os.size * k)
  let index := u + ts.length * offset
  let some cfg := s.initial.get index | throw (IO.userError "原位为空")
  check (t.candidates.get offset == some cfg) "原域与反算地址不同"
  let some day := (Key.items (Key.fld cfg "calendar")).head? | throw (IO.userError "缺日历")
  let roles := (Key.items (Key.fld cfg "roster")).map fun item =>
    (Key.fld item "name", Key.fld (Key.fld item "role") "front")
  check (Key.fld day "actor" == .str x.actor && roles.length == x.roles.length &&
    x.roles.all fun (a,r) => roles.contains (.str a,.str r)) "原位赋值不同"
  return ⟨u,offset,ts.length,index,cfg⟩

def callSite (s : Session) (site : Site) (hint : Bool) : IO Bool := do
  let u := turn site.index hint
  match Session.candidate s.plan.q ⟨s.origin,u⟩ (Session.originalAddress u) 0 site.index with
  | .empty => throw (IO.userError "合法项成了空洞")
  | .defer x =>
    check (x.page.turn == u && x.page.origin.version == s.version) "暂缓项错位"
    return false
  | .ticket k =>
    check (k.fast && k.w == site.j.compress && k.depth == s.plan.q.budget 0 &&
      decide (k.address = Session.originalAddress u)) "票据错位"
    return true

/-- 反事实分支可能先经过若干条无消息边。逐步验证原域恰一项，
    直到首次越过目标。只要有全等停支、多值分叉、截断或异常便不能通过。 -/
def conflict (q : Query) (s : State) : IO (List Nat × List (List Msg)) := do
  let mut cur := s
  let mut pts := []
  for _ in [:20] do
    check (fits q.target cur && !exactView q.target cur) "冲突点之前应严格相容"
    let some n ← IO.ofExcept (normalize Round.program cur) | throw (IO.userError "冲突前终局")
    let [l] := n.page 0 n.dom.card | throw (IO.userError s!"冲突前出现分叉 {n.node.point}")
    let next ← IO.ofExcept (step Round.program cur l)
    pts := n.node.point :: pts
    if !fits q.target next then
      return (pts.reverse, q.target.map fun v =>
        (visible next v.seat).drop (visible cur v.seat).length)
    cur := next
  throw (IO.userError "冲突点超出验收界")

def atCut (p : Trace) (base bad : Sample) (aud : String) : IO Unit := do
  let i := base.cut
  check (p.points[i]? == some base.point) s!"正式点不符 {base.point} {repr p.points[i]?}"
  let some old := p.states[i-1]? | throw (IO.userError "缺原父")
  let some post := p.states[i]? | throw (IO.userError "缺原子")
  let q ← p.query (i-1) aud
  let next ← p.query i aud
  check (next.extendsOld q && next != q) "没有新增证据"
  let before ← IO.ofExcept (Session.start q 1 [])
  let after ← IO.ofExcept (Session.start next 2 [])
  for v in [base,bad] do
    let same := v.tag == base.tag
    let a ← locate before v
    let b ← locate after v
    check (a.index == b.index && a.j == b.j) "本例须为相同地址"
    let raw ← IO.ofExcept (Json.parse a.j.compress)
    let root ← IO.ofExcept (Flow.beginGame Round.program Round.extra raw)
    check (q.agrees raw root && next.agrees raw root) "初见不等"
    -- 甲首轮关键人物可引出被主死遮蔽的死时尾，乙未必走相同步数。
    let u ← if base.point == 312 && !same then do
      let other ← witness raw 91 none
      let some z := other.states.toList.find? fun z =>
        z.now.lookup "loop" == some (.n 2) &&
          other.points[z.log.length]? == some 311 && exactView q.target z
        | throw (IO.userError "乙缺第二轮同观的死亡批")
      pure z
    else IO.ofExcept (replay Round.program root (old.log.map Event.label))
    check (exactView q.target u) s!"{v.tag} 原支时间 {i-1} 之前已经不等"
    let some n ← IO.ofExcept (normalize Round.program u) | throw (IO.userError "反例终局")
    let [l] := n.page 0 n.dom.card | throw (IO.userError s!"{v.tag} 预期单步强制")
    let w ← IO.ofExcept (step Round.program u l)
    check (exactView next.target w == same) s!"{v.tag} 单步反事实与预期不符"
    if same then check (exactView next.target post && n.node.point == v.point) "见证未到达"
    let (via,received) ← if same then pure ([],[]) else conflict next u
    let wanted := next.target.map fun v => v.msgs.drop (visible u v.seat).length
    let h ← callSite before a true
    let f ← callSite before a false
    let h' ← callSite after b true
    let f' ← callSite after b false
    IO.println (Json.mkObj [("node",toJson base.point),("cut",toJson i),("seat",toJson aud),
      ("tag",.str v.tag),("positive",toJson same),("panel",toJson a.pos),("panels",toJson a.stride),
      ("offset",toJson a.offset),("index",toJson a.index),("H",toJson (turn a.index true)),
      ("F",toJson (turn a.index false)),("beforeSteps",toJson u.log.length),
      ("expectedDelta",toJson wanted),("forcedPoints",toJson via),("conflictingDelta",toJson received),
      ("counterPoint",toJson n.node.point),
      ("before",toJson [h,f]),("after",toJson [h',f'])]).compress
    (← IO.getStdout).flush

def run (args : List String) : IO Unit := do
  let b ← witness config 91 none
  check (!b.points.contains 317) "BTX 路径不应进 317"
  let cases ← IO.ofExcept (Json.parse (← IO.FS.readFile "audit/isolated.json"))
  let some data := (Key.items (Key.fld cases "cases"))[8]? | throw (IO.userError "缺 MC-8")
  let c ← witness (Key.fld data "config") 44 (some (Key.items (Key.fld data "inputs")))
  for (x,y) in pairs do
    if args.isEmpty || args.contains (toString x.point) then
      for aud in ["0","1","2","joint"] do
        if !args.contains "quick" || aud == "joint" then
          atCut (if x.point == 317 then c else b) x y aud

end Audit.HospitalCases

def main (args : List String) : IO Unit := Audit.HospitalCases.run args
