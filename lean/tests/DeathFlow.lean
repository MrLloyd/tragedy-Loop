import Finite.Dusk
import Finite.DeathPlot
import Rules.DuskFlow

/-! G4 与 WM 局部代入。只提供冻结初盘，之后所有修改经统一 step。
    制作到终局的另一条预期见 audit/algebra/death-wm.md。 -/
open Rule
namespace TestFlow
open Rule.Casting Rule.Deal Rule.Flow

def commit (k : String) (p : Nat) (rs : E) (target : String) : Machine.Node :=
  { key := k, point := p, effect :=
    ⟨patch Death.commitWrites,expr "G3.主死公告",next target,Death.prepare rs⟩ }

def nodes : List Machine.Node :=
  [commit "医院事故" 201 (.call "MC.E4/效果" (expr "G10.实参")) "MC死时",
   commit "猎奇杀人" 201 (.call "MC.E8/首段" (card "医生")) "MC死时",
   std "MC死时" 202 (patch Dusk.deathWrites) (expr "G4.死时消息") (next "来源尾"),
   std "来源尾" 203 (patch Dusk.tailWrites (.b false)) silent (next "重复返回"),
   std "重复返回" 203 (patch Dusk.tailWrites (.b false)) silent (next "轮末"),
   commit "同时死亡" 201 (Death.death (f "serial") (card "护士")) "WM死时",
   std "WM死时" 202 (patch Dusk.deathWrites) (expr "G4.死时消息") (next "任意"),
   std "任意" 204 [] silent (next "日末") (.select History.author (Death.words ["结束"])) "end",
   commit "日末" 201 (expr "G9.日末主死") "轮末",
   std "轮末" 205 [] silent [(.b true,.endGame History.author)]]

def access : List (Nat × List String) :=
  [(201,(Death.prepareWrites ++ Death.commitWrites).map Write.field),
   (202,Dusk.deathWrites.map Write.field),(203,Dusk.tailWrites.map Write.field),(204,[]),(205,[])]
def extra : Row := Round.initial ++ Dusk.initial ++
  [("revealed",.many .seq (.pair cardT roleT) []),("madNight",.b false),("noHost",.b false)]
def testNodes := nodes ++ Dusk.nodes ++
  [std "九步尾" 205 [] silent (fork Stock.anyDemand "轮末" "任意")]
def program : Machine.Program :=
  {assemble testNodes (Dusk.roots ++ Dusk.library ++ Death.flowLibrary ++ Stock.roots)
    extra (access ++ Dusk.access) with nodes := testNodes}
def auto : Machine.Label := ⟨.auto,[]⟩
def endJ : Machine.Label := ⟨.pick ["J"],[.key "文本" "结束"]⟩

def c (a : String) := V.key "卡" a
def texts (xs : List String) := V.many .seq Casting.textT (xs.map (V.key "文本"))
def cards (xs : List String) := V.many .seq cardT (xs.map c)
def cells (xs : List (String × String × Nat)) : V :=
  .many .seq countT (xs.map fun (a,k,n) => .pair (.pair (.key "位置" a) (.key "种类" k)) (.n n))
def initial (m address : String) (roles : List (String × String)) (extra : Row) : Machine.State :=
  let defaults : Row := Casting.extras.map fun (k,t) => ("extra." ++ k,.null t)
  let cast := roles.map fun (a,r) => V.pair (c a)
    (.pair (.just (.pair (.key "身份" r) (.null roleT)))
      (.pair (.just (.key "区域" "医院")) (.many .seq sourceT [])))
  let common : Row := defaults ++ [("roster",.many .seq castT cast),
    ("m",.key "模组" m),("y",.key "规则" (m ++ ".R3")),("x",.many .seq ruleT []),
    ("loops",.n 2),("days",.n 1),("d",.just (.n 1)),("talk",.n 0),("serial",.n 47),("day",.n 1),
    ("phase",.key "文本" (if m == "MC" then "7" else "9")),
    ("loc",.many .seq locT (roles.map fun (a,_) => .pair (c a) (.key "区域" "医院"))),
    ("roleMap",.many .seq ordT (roles.map fun (a,r) => .pair (c a)
      (.pair (.key "身份" r) (.null roleT))))]
  let row := (common ++ extra).foldl (fun r x => overwrite r x.1 x.2) (seed ++ TestFlow.extra)
  ⟨row,.live (.run ⟨address,[]⟩) [],[]⟩
def expect (p : Bool) (reason : String) : IO Unit :=
  unless p do throw (IO.userError reason)
def readResult (r : Result α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError e)
def check (s : Machine.State) (k : String) (val : V) : IO Unit :=
  expect (s.now.lookup k == some val) s!"{k} 期望 {repr val}，实得 {repr (s.now.lookup k)}"
def takeStep (s : Machine.State) (l := auto) : IO Machine.State := do
  let ls ← readResult (Machine.enabled program s)
  expect (ls == [l]) "标签域不唯一"
  let u ← readResult (Machine.step program s l)
  expect (u.log.length == s.log.length + 1) "未追加历史"
  let keys := u.now.map Prod.fst
  expect (keys.eraseDups == keys && u.now.all (fun x => x.2.valid)) "重复字段或无效值"
  return u
def result (s : Machine.State) (key : String) (a : V := .b true) : IO V :=
  readResult (eval program.library (restrict program.schema 205 (Machine.snapshot s)) []
    (.call key (.lit a)))
def seenBy (s : Machine.State) (seat kind : String) :=
  ((Machine.observe s seat s.log.length).getD []).filter (·.1 == kind)

def mc (lastSegment : Bool) : IO Unit := do
  let start := if lastSegment then "医院事故" else "猎奇杀人"
  let before := cells [("医院","密",2),("护士","不安",5)]
  let pending := if lastSegment then [] else ["不安扩散"]
  let s := initial "MC" start [("医生","关键人物"),("护士","愚者")]
    [("eventActors",cards ["护士"]),("tokens",before),("tailSegments",texts pending)]
  let a ← takeStep s
  let dead := if lastSegment then ["医生","护士"] else ["医生"]
  let demand := if lastSegment then ["主人公死亡"] else []
  check a "dead" (cards dead)
  check a "actualDeaths" (cards dead)
  check a "demands" (texts demand)
  check a "tokens" before
  let b ← takeStep a
  check b "demands" (texts (demand ++ ["失败"]))
  let status ← result b "G8.事件尾" (.b false)
  expect (status == .key "文本" (if lastSegment then "完成" else "中断")) "余段判断错误"
  let d ← takeStep b
  let entries := if lastSegment then [texts ["事件","47"]] else []
  let done := V.many .seq (.many .seq Casting.textT) entries
  let rest := if lastSegment then cells [("医院","密",2)] else before
  check d "completed" done
  check d "tokens" rest
  let e ← takeStep d
  check e "completed" done
  check e "tokens" rest
  let replayed ← readResult (Machine.replay program s [auto,auto,auto,auto])
  expect (e == replayed) "回放首差"
  for seat in ["J","0","1","2"] do
    let backstage := if seat == "J" then [("幕后效果",["医生/关键人物/失败"])] else []
    expect (seenBy e seat "幕后效果" == backstage) "死时私信泄露或缺失"

def wm (ex : Nat) (soldier : Bool) (duel : Nat) : IO Unit := do
  let s := initial "WM" "同时死亡" [("医生","杀人狂"),("护士","深潜者")]
    [("meter",.just (.n ex)),("soldier",.b soldier),("d",.just (.n duel))]
  let a ← takeStep s
  check a "dead" (cards ["护士"])
  check a "meter" (.just (.n ex))
  let b ← takeStep a
  check b "meter" (.just (.n (ex+1)))
  check b "raises" (.b true)
  check b "demands" (texts [])
  for seat in ["J","0","1","2"] do
    expect (seenBy b seat "揭示" == [("揭示",["护士","深潜者"])]) "揭示缺失"
    let backstage := if seat == "J" then [("幕后效果",["护士/深潜者/槽"])] else []
    expect (seenBy b seat "幕后效果" == backstage) "死时私信泄露或缺失"
  let c ← takeStep b endJ
  let d ← takeStep c
  let mad := ex+1 >= 4 && !soldier
  check d "demands" (texts (if mad then ["主人公死亡"] else []))
  for seat in ["J","0","1","2"] do
    expect ((seenBy d seat "主人公死亡").length == (if mad then 1 else 0)) "重复或缺少主人公死亡消息"
  let code ← result d "G11.轮末分流"
  let want := if mad then (if duel == 0 then "J胜" else "决战准备") else "胜利"
  expect (code == .key "文本" want) "轮末分流"
  let replayed ← readResult (Machine.replay program s [auto,auto,endJ,auto])
  expect (d == replayed) "重放与逐步执行不符"

def mandatory : IO Unit := do
  let s := initial "WM" "九强制" [("医生","杀人狂"),("护士","深潜者")]
    [("meter",.just (.n 3))]
  let b ← readResult (Machine.replay program s (List.replicate 8 auto))
  check b "meter" (.just (.n 4))
  check b "dead" (cards ["护士"])
  check b "demands" (texts [])
  expect (seenBy b "J" "幕后效果" ==
    [("幕后效果",["医生/杀人狂/死亡"]),("幕后效果",["护士/深潜者/槽"])]) "强制幕后"
  let d ← readResult (Machine.replay program b [endJ,auto])
  check d "demands" (texts ["主人公死亡"])

def sites (xs : List String) := V.many .seq placeT (xs.map (V.key "位置"))
def curse (actor : String) : Machine.Label :=
  ⟨.pick ["J"],[.pair (.key "文本" "地缚") (texts ["J",actor,";"])]⟩
def possession (key : Bool) : IO Unit := do
  let before := sites ["库存","医生","医院","医生"]
  let during := sites ["库存","医生","护士","医生"]
  let after := sites ["库存","医院","护士","医院"]
  let s := initial "HSA" "九强制" [("医生",if key then "关键人物" else "平民"),("护士","平民")]
    [("attached",before),("tokens",cells [("医生","护",1)])]
  let labels ← readResult (Machine.enabled program s)
  expect (labels == [curse "医生",curse "护士"]) s!"地缚参数 {repr labels}"
  let a ← readResult (Machine.step program s (curse "护士"))
  check a "attached" before
  let b ← takeStep a
  check b "oldSites" before
  check b "attached" during
  check b "dead" (cards ["医生"])
  check b "tokens" (cells [])
  let count := if key then 4 else 3
  let d ← readResult (Machine.replay program b (List.replicate count auto))
  check d "attached" (if key then during else after)
  check d "demands" (texts (if key then ["失败"] else []))
  let exit := if key then "九步尾" else "九前步尾"
  expect (d.pc == .live (.run ⟨exit,[]⟩) []) "地缚出口"

def checks : IO Unit := do
  readResult (Machine.verify program)
  mc true
  mc false
  mandatory
  possession false
  possession true
  for ex in [2,3,30,31] do
    for soldier in [true,false] do
      for d in [0,1] do wm ex soldier d
  IO.println "G10 实位医院与猎奇余段、愚者完成、WM 死时揭示、真实升槽、日末判定及分流通过。"
end TestFlow

#print axioms Rule.Death.instance_exact
#print axioms Rule.Death.tally_perm
#print axioms Rule.Death.reduce_damage
#print axioms Rule.Dusk.close_exact
#print axioms Rule.Dusk.route_exact
#print axioms Rule.Dusk.completion_exact

def main : IO Unit := TestFlow.checks
