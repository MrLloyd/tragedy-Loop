import Finite.EventTracks
import Finite.BatchFacets

open Rule
namespace TestEvent
open Casting Deal Flow

def extras : Row := Round.initial ++ Event.initial ++ Dusk.initial ++
  [("revealed",.many .seq (.pair cardT roleT) []),("followTargets",.many .seq cardT [])]
def endAt (k : String) : Machine.Node :=
  std k 399 [] silent [(.b true,.endGame History.author)]
-- 被调用事件正常结束交给友好续成，中断时直接交给友好返回。
def path := Event.nodes ++ [endAt "友好续成",endAt "友好返回",endAt "事件尾",endAt "七步尾"]
def program : Machine.Program :=
  {assemble path (Event.library ++ Dusk.roots ++ Dusk.library ++ Death.flowLibrary ++ Stock.roots)
    extras (Event.access ++ [(399,[])]) with nodes := path}
def ensure (b : Bool) (why : String) : IO Unit := unless b do throw (IO.userError why)
def readResult (r : Result α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError e)
def audit : IO Unit := do
  let p := program
  readResult (Book.audit ⟨p.schema,310,p.library⟩)
  for n in path do readResult (Machine.verifyNode p n)
  let amputated := {p with nodes := p.nodes.filter (·.key != "七段/6")}
  let .error e := Machine.verifyNode amputated (Event.continuing 4)
    | throw (IO.userError "删去第六层后仍获接纳")
  ensure (e == "七续/5 悬空续点 七段/6") e
  let .many _ _ xs := Constants.incidents | throw (IO.userError "事件常量")
  let rows ← xs.mapM fun x => do
    let .pair _ (.pair (.key _ k) (.key _ t)) := x | throw (IO.userError "行")
    return (k,t)
  let actual := Event.catalogue.map fun (k,t,_) => (k,t)
  ensure (rows.length == 93 && Event.recipes.length == 48 && actual.length == rows.length &&
    rows.all (fun x => actual.count x == 1)) "93 条事件与常量不一致"
  IO.println "G8 静态检查及全部 93 键、48 名绑定通过。"

def c (a : String) := V.key "卡" a
def txts (xs : List String) := V.many .seq textT (xs.map (V.key "文本"))
def cards (xs : List String) := V.many .seq cardT (xs.map c)
def cells (xs : List (String × String × Nat)) : V :=
  .many .seq countT (xs.map fun (a,k,n) => .pair (.pair (.key "位置" a) (.key "种类" k)) (.n n))
def atCalendar (m k title a : String) (extra : Row := []) (entry := "七事件") : Machine.State :=
  let roles := [("医生","关键人物"),("护士","愚者")]
  let defaults : Row := Casting.extras.map fun (k,t) => ("extra." ++ k,.null t)
  let cast := roles.map fun (a,r) => V.pair (c a)
    (.pair (.just (.pair (.key "身份" r) (.null roleT)))
      (.pair (.just (.key "区域" "医院")) (.many .seq sourceT [])))
  let common : Row := defaults ++ [("roster",.many .seq castT cast),
    ("calendar",.many .seq dayT [.pair (.n 1) (.pair (.key "文本" title) (.pair (.key "文本" "")
      (.pair (.key "事件" k) (.pair (.key "当事人" a) (.key "文本" "")))))]),
    ("m",.key "模组" m),("y",.key "规则" (m ++ ".R3")),("x",.many .seq ruleT []),
    ("loops",.n 2),("days",.n 2),("d",.just (.n 1)),("talk",.n 0),("day",.n 1),
    ("phase",.key "文本" "7"),("meter",.just (.n 0)),("extra.limit",.null .nat),
    ("tokens",cells [("医院","密",2),("护士","不安",5)]),
    ("loc",.many .seq locT (roles.map fun (a,_) => .pair (c a) (.key "区域" "医院"))),
    ("roleMap",.many .seq ordT (roles.map fun (a,r) => .pair (c a)
      (.pair (.key "身份" r) (.null roleT))))]
  let row := (common ++ extra).foldl (fun r x => overwrite r x.1 x.2) (seed ++ extras)
  ⟨row,.live (.run ⟨entry,[]⟩) [],[]⟩
def auto : Machine.Label := ⟨.auto,[]⟩
def choice (seat : String) (xs : List String) : Machine.Label :=
  ⟨.pick [seat],[.pair (.key "文本" "事件参数") (txts ([seat] ++ xs ++ [";"]))]⟩
def checked (s : Machine.State) (k : String) (x : V) : IO Unit :=
  ensure (s.now.lookup k == some x) s!"{k} 期望 {repr x} 实得 {repr (s.now.lookup k)}"
def mc (hospital : Bool) : IO Unit := do
  let s := if hospital then atCalendar "MC" "MC.E4" "医院事故" "护士"
           else atCalendar "MC" "MC.E8" "猎奇杀人" "护士"
  let m ← readResult (Machine.step program s auto)
  checked m "eventActors" (cards ["护士"])
  checked m "meter" (.just (.n (if hospital then 1 else 2)))
  let l := if hospital then auto else choice "J" ["医生"]
  let after ← readResult (Machine.replay program m [l,auto,auto,auto,auto])
  let p ← if hospital then readResult (Machine.replay program after [auto,auto,auto])
           else readResult (Machine.step program after auto)
  checked p "dead" (cards (if hospital then ["医生","护士"] else ["医生"]))
  checked p "demands" (txts (if hospital then ["主人公死亡","失败"] else ["失败"]))
  checked p "completed" (.many .seq Joint.strings (if hospital then [txts ["事件","0"]] else []))
  let some (.many _ _ stock) := p.now.lookup "tokens" | throw (IO.userError "实物字段")
  let .many _ _ expected := cells (if hospital then [("医院","密",2)] else
    [("医院","密",2),("护士","不安",5)]) | throw (IO.userError "实物预期")
  ensure (V.pack .bag countT stock == V.pack .bag countT expected) "愚者实不安应按完成扣耗"
  let q ← readResult (Machine.step program p auto)
  ensure (q.pc == .live (.run ⟨"七步尾",[]⟩) []) "出口错误"
  IO.println s!"MC {if hospital then "医院事故" else "猎奇杀人"} 由实际日历到动作步尾通过。"

def sample (k title : String) (called : Bool) (alternate := false) (front := "护士") :=
  let m := (k.splitOn ".").headD ""
  let crowd := ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"].contains k
  let actor := if crowd then "医院" else front
  let active := ["医生",front,"AI"]
  let z := V.key "区域" "医院"
  let people := active.map fun a => V.pair (c a) (.pair (.key "身份" "平民") (.null roleT))
  let cast := active.map fun a => V.pair (c a) (.pair (.null faceT)
    (.pair (.just z) (.many .seq sourceT [])))
  let docket : Row :=
    [("roleMap",.many .seq ordT people),("roster",.many .seq castT cast),
     ("loc",.many .seq locT (active.map fun a => .pair (c a) z)),
     ("leader",.just (.key "席" "0")),("callTitle",.key "文本" title),
     ("tokens",cells [("医院","密",2),(front,"密",8),(front,"友",8),(front,"不安",8),
       ("医生","密",3),("AI","密",2)]),
     ("occurred",.many .seq .nat (if alternate then [.n 1] else []))]
  atCalendar m k title actor docket (if called then "七调用" else "七事件")

def finish (s : Machine.State) (route := "") : IO Machine.State := do
  let mut t := s
  let mut visited : List String := []
  for _ in path do
    let .live (.run frame) _ := t.pc | throw (IO.userError "丢失阶段出口")
    if ["七步尾","事件尾","友好续成"].contains frame.address then return t
    ensure (!visited.contains frame.address) s!"重复地址 {frame.address}"
    visited := frame.address :: visited
    let some n ← readResult (Machine.normalize program t) | throw (IO.userError "提前终局")
    let some row := n.dom.nth? 0 | throw (IO.userError "首项缺失")
    let preferred := choice "J" [route]
    let label : Machine.Label := if route != "" && n.accepts preferred then preferred else ⟨n.mode,row⟩
    t ← readResult (Machine.dispatch program t label (some n))
  throw (IO.userError "有限地址未覆盖")

def submissions (q : Machine.State) :=
  (q.log.filter fun e => match e.next with
    | .live (.run p) _ => p.address.startsWith "七提交"
    | _ => false).length

def maxStages (k title route : String) : IO Unit := do
  let q ← finish (sample k title false false "教主") route
  ensure (submissions q == 6) s!"{k} {route} 教主应为六段，实得 {submissions q}"
  checked q "occurred" (.many .seq .nat [.n 1])
  checked q "completed" (.many .seq Joint.strings [txts ["事件","0"]])
  checked q "eventTracks" (.many .seq Event.planT [.many .seq Event.stageT []])
  if route != "" then
    ensure ((q.log.filter (·.label == choice "J" [route])).length == 2) "两次子调用应分别选择"
  IO.println s!"{k} {route} 教主六段验证通过。"

def sweep (invoked : Bool) : IO Unit := do
  for (k,title,width) in Event.catalogue do
    let q ← finish (sample k title invoked)
    checked q "occurred" (.many .seq .nat (if invoked then [] else [.n 1]))
    checked q "inLoop" (.many .seq .nat (if invoked then [] else [.n 1]))
    checked q "firstHit" (.b (!invoked))
    let count := submissions q
    ensure (count == width + if ["AHR.E7","MZ.E11"].contains k then 1 else 0) s!"段数有误 {k}"
    let here := q.log.flatMap (fun e => Machine.project "0" e.messages)
    let actual := here.filter (·.1 == "事件")
    ensure (actual == if invoked then [] else [("事件",[title,"发生"])]) s!"发生不符 {k}"
    let expected := if invoked then "友好续成" else "七步尾"
    ensure (q.pc == .live (.run ⟨expected,[]⟩) []) s!"出口不符 {k}"
    IO.println s!"{k} {title} 调用={invoked} 边={q.log.length}"

open SameBatch

def bothOrders (start : Machine.State) (ending : Machine.State) : IO Unit := do
  let ls := ending.log.map Machine.Event.label
  let t ← readResult (suffix (fun _ => standard reversed) program start ls)
  ensure (t == ending) "逆序参数及提交的完整重放不同"
  for seat in ["J","0","1","2"] do
    for i in List.range (ls.length+1) do
      ensure (Machine.observe ending seat i == Machine.observe t seat i) "逆序历史投影不同"

def permuteSources : IO Unit := do
  let group := ["临时工","临时工？","职员","仙人"]
  let place := V.key "区域" "都市"
  let people := group.map fun a => V.pair (c a) (.pair (.key "身份" "平民") (.null roleT))
  let cast := group.map fun a => V.pair (c a) (.pair (.null faceT)
    (.pair (.just place) (.many .seq sourceT [])))
  let s := atCalendar "HSA" "HSA.E4" "孤守" "临时工"
    [("roleMap",.many .seq ordT people),("roster",.many .seq castT cast),
     ("loc",.many .seq locT (group.map fun a => .pair (c a) place)),
     ("tokens",cells [("临时工","不安",5),("临时工？","不安",5)]),("extra.limit",.just (.n 1))]
  let a ← readResult (Machine.step program s auto)
  checked a "eventActors" (cards ["临时工","临时工？"])
  let snap := restrict program.schema 310 (Machine.snapshot a)
  let lib := program.library
  let left ← readResult (neighborhoods straight lib snap [])
  let right ← readResult (neighborhoods reversed lib snap [])
  ensure (left == right) "邻域置换首差"
  let .many _ _ rows := right | throw (IO.userError "邻域类型")
  ensure (rows == [cards ["临时工？","职员","仙人"],cards ["临时工","职员","仙人"]]) "来源错位"
  ensure (rows != rows.reverse) "应拒绝交换来源的故障副本"
  let size ← readResult (width reversed lib snap [])
  ensure (size == .n 4) "共用目标不止四个"
  let ls ← readResult (labels (standard reversed) program a)
  ensure (ls.length == 81 && ls == (← readResult (Machine.enabled program a))) "逆序孤守参数"
  let some l := ls[7]? | throw (IO.userError "缺少第八个选择")
  let child ← readResult (attempt (standard reversed) program a l)
  ensure (child == (← readResult (Machine.step program a l))) "生成私信不同"
  let grouped := restrict program.schema 310 (Machine.snapshot child)
  let .many _ _ ps ← readResult (movement reversed lib grouped []) | throw (IO.userError "移动类型")
  ensure (ps.length == 6 && ps.eraseDups.length == 4) "重数或同卡同地不对"
  checked child "moves" (.many .seq locT ps)
  let endState ← finish child
  bothOrders s endState
  let casualty := atCalendar "MC" "MC.E4" "医院事故" "护士"
  let affected ← readResult (Machine.step program casualty auto)
  let some (_,ds) := locate Event.table.key lib | throw (IO.userError "无候选表")
  let ordinary := restrict program.schema 310 (Machine.snapshot affected)
  let menu ← readResult (menuBy reversed lib ds ordinary [])
  ensure (menu == (← readResult (eval lib ordinary [] Event.menu))) "事故参数首差"
  let result ← finish affected
  checked result "demands" (txts ["主人公死亡","失败"])
  checked result "completed" (.many .seq Joint.strings [txts ["事件","0"]])
  bothOrders casualty result
  IO.println "逆序生成、提交、死时、双来源私信与逐席任意截回一致。"
end TestEvent

#print axioms Rule.Event.catalogue_checked
#print axioms Rule.Event.address_valid
#print axioms Rule.Event.evaluated_tracks
#print axioms Rule.SameBatch.through_observation
#print axioms Rule.SameBatch.event_unchanged

def main (args : List String) : IO Unit := do
  TestEvent.audit
  TestEvent.mc true
  TestEvent.mc false
  TestEvent.maxStages "MC.E8" "猎奇杀人" ""
  TestEvent.maxStages "AHR.E7" "空想事件" "次元歪曲"
  TestEvent.maxStages "AHR.E7" "空想事件" "遗失物"
  TestEvent.permuteSources
  if args.contains "全部" then TestEvent.sweep false
  if args.contains "调用" then TestEvent.sweep true
