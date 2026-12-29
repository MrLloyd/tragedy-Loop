import Protagonist.Stages
import Protagonist.Occurrence
import Protagonist.Schedule

/-! 合法前缀和局部代入分开。前者重放固定标签，后者只检验受审控制点与完整发布。 -/
open Rule Rule.Machine Joint
namespace StageCases

def check (msg : String) (pass : Bool) : IO Unit := do
  unless pass do throw (IO.userError msg)

def read (file : String) : IO Lean.Json := do
  IO.ofExcept (Lean.Json.parse (← IO.FS.readFile ("audit/joint/fixtures/" ++ file ++ ".json")))

def seedOf (j : Lean.Json) : IO State := do
  IO.ofExcept (Flow.beginGame Round.program Round.extra (← IO.ofExcept (j.getObjVal? "config")))

def normal (s : State) : IO Normal := do
  let some n ← IO.ofExcept (normalize Round.program s) | throw (IO.userError "意外终局")
  return n

def act (s : State) (n : Normal) (l : Label) : IO State := do
  check ("域 " ++ n.node.key) (n.accepts l)
  IO.ofExcept (execute Round.program s n l)

def go (s : State) (pt : Nat) : IO State := do
  let n ← normal s
  check s!"需要 {pt}，实际 {n.node.point}" (n.node.point == pt)
  let [l] := n.labels | throw (IO.userError s!"{pt} 非单选")
  act s n l

def seats := ["0","1","2"]

def target (j : Lean.Json) : IO Target := do
  let vs : List Lean.Json ← IO.ofExcept (j.getObjValAs? _ "views")
  -- 两个 FS 固定样本中，只有第 43、112 步的队长结束产生主人公选择回执。
  let labels : List Lean.Json ← IO.ofExcept (j.getObjValAs? _ "labels")
  let groups := if labels.length == 161 then [[1,0,0],[0,1,0]] else [[1,0,0]]
  (seats.zip vs).zipIdx.mapM fun ((p,v),k) => do
    let ms : List Msg ← IO.ofExcept (v.getObjValAs? _ "messages")
    return ⟨p,ms.map canon,groupColumn groups k⟩

def atCut (s : State) : Target :=
  let groups := Rule.Protocol.choiceGroups seats s.log
  seats.zipIdx.map fun (p,k) => ⟨p,visible s p,groupColumn groups k⟩

def perturb (h : Target) : Target := h.map fun v =>
  {v with msgs := v.msgs.dropLast ++ [("事件",["错误","发生"])]}

def bySeat (h : Target) : List Target := h :: h.map (fun v => [{v with counts := v.counts.filter (· != 0)}])

def facePairs (l : Label) : List (String × String) :=
  let k := l.values.length / 2
  ((l.values.take k).zip (l.values.drop k)).filterMap fun
    | (.pair _ (.pair (.key "牌" kind) _),.key "位置" y) => some (kind,y)
    | _ => none

def sameFaces (l m : Label) : Bool :=
  let order := fun (a b : String × String) => compare a b != .gt
  (facePairs l).mergeSort order == (facePairs m).mergeSort order

def witness (j : Lean.Json) : IO Unit := do
  let labels : List Lean.Json ← IO.ofExcept (j.getObjValAs? _ "labels")
  let h ← target j
  let mut s ← seedOf j
  let mut cnt := 0
  let mut steps := 0
  let mut playRows := []
  for raw in labels do
    let n ← normal s
    let l ← IO.ofExcept (Protocol.parseLabel n raw)
    let t ← act s n l
    steps := steps+1
    check s!"正式发布第 {steps} 边" (fits h t)
    if n.node.point == 20 then
      let backs := atCut t
      for view in bySeat h do
        let kept := choices view s n
        check s!"翻开前置第 {steps} 边" (kept.contains l && kept.all (sameFaces l))
        let late := choices (perturb view) s n
        check s!"后段冲突第 {steps} 边" (kept == late && late.all (sameFaces l))
      for cut in bySeat backs do
        check s!"仅牌背第 {steps} 边" ((choices cut s n).contains l)
      let fixed := choices h s n
      let partials := choices backs s n
      if n.node.key == "后手放置" then
        check "同种实例或未知种类未保留" (fixed.length == 2 && partials.length > fixed.length)
      else
        check "主人公暗置消息" (fixed == [l])
        let v := backs.find? fun w => (w.msgs.getLast?.map Prod.fst) == some "暗置"
        let some owner := v | throw (IO.userError "缺少暗置")
        check "截断私信仍可接受" (!fits [{owner with msgs := owner.msgs.dropLast}] t)
      playRows := playRows ++ [(steps,n.dom.card,partials.length,fixed.length)]
    if [33,53,54,501,508].contains n.node.point then
      let xs := choices h s n
      check s!"来源第 {steps} 边" (xs.contains l && xs.length == n.dom.card)
      if [53,54].contains n.node.point then
        cnt := cnt+1
        if steps == 33 || steps == 91 then
          check "未优先反查学校加密" (Sources.targetSources n.node (nextTokens h s) l)
          check "来源前排" (xs.head?.any (Sources.targetSources n.node (nextTokens h s)))
    if n.node.point == 301 then
      let some r := Occurrence.instantiated n t | throw (IO.userError "缺登记")
      check "FS 当事" (r.actors == ["大小姐"] && r.hit && r.first && r.total == 1)
    s := t
  check "截点" (exactView h s && !fits (perturb h) s && cnt == 4 && steps == 92)
  IO.println s!"FS 合法轨迹 {steps} 边，逐席无差异，负例首次差异在末边，⑤⑨任意边 {cnt} 次"
  IO.println s!"（边号，原域，仅牌背，翻开） {repr playRows}，后段冲突无关实牌完整配对 0"

def replaceAt (s : State) (key : String) (xs : Row) : State :=
  {s with
    pc := .live (.run ⟨key,[]⟩) []
    now := xs.foldl (fun r (k,x) => overwrite r k x) s.now}

def expr (s : State) (pt : Nat) (e : E) : IO V :=
  IO.ofExcept (eval Round.program.library (restrict Round.program.schema pt (snapshot s)) [] e)

def card := V.key "卡"
def area := V.key "区域"
def pos := V.key "位置"
def cards (xs : List String) := V.many .seq Casting.cardT (xs.map card)
def places (xs : List String) := V.many .seq Deal.placeT (xs.map pos)
def counts (xs : List (String × String × Nat)) :=
  V.many .seq Deal.countT (xs.map fun (a,k,n) => .pair ((pos a).pair (.key "种类" k)) (.n n))
def loc (xs : List (String × String)) :=
  V.many .seq Deal.locT (xs.map fun (a,z) => (card a).pair (area z))
def roles (xs : List (String × String)) :=
  V.many .seq Casting.ordT (xs.map fun (a,r) =>
    (card a).pair (.pair (.key "身份" r) (.null Casting.roleT)))
def values : V → List V
  | .many .seq _ xs => xs
  | _ => []
def field (s : State) (k : String) := (s.now.lookup k).getD (.null .nat)
def entry (p kind zone : String) (z : String := "") : V :=
  .pair (.pair (.key "席" p) (.pair (.key "牌" kind) (.n 1)))
    (.pair (.key "牌区" zone) (if z.isEmpty then .null Deal.placeT else .just (pos z)))

def placement (seed : State) : IO Unit := do
  let b := replaceAt seed "后手放置" [("day",.n 1),("loc",loc [("医生","医院"),("幻想","医院")])]
  for (m,r) in [("HSA","狼人"),("MZ","预言家")] do
    let s := replaceAt b "后手放置" [("m",.key "模组" m),("roleMap",roles [("医生",r)])]
    let j ← expr s 20 (.call "G6.落点" (Deal.seat "J"))
    let h ← expr s 20 (.call "G6.落点" (Deal.seat "0"))
    check (m ++ " 身份落点") (!(values j).contains (pos "医生") && (values h).contains (pos "医生"))
    check "幻想禁置" (!(values h).contains (pos "幻想") && !(values j).contains (pos "幻想"))
    let s' := replaceAt s "后手放置" [("y",.key "规则" "MZ.R1"),("attached",places ["医生"]),
      ("banAttachment",.b true)]
    if m == "MZ" then
      let j' ← expr s' 20 (.call "G6.落点" (Deal.seat "J"))
      let h' ← expr s' 20 (.call "G6.落点" (Deal.seat "0"))
      check "附身覆盖及禁附着" ((values j').contains (pos "医生") && !(values h').contains (pos "医生"))
  let ll := replaceAt b "后手放置" [("m",.key "模组" "LL"),("keyDays",.many .seq .nat [.n 1])]
  check "LL 张数" ((← expr ll 20 (.call "G6.张数" (Deal.seat "J"))) == .n 1 &&
    (← expr b 20 (.call "G6.张数" (Deal.seat "J"))) == .n 3)
  let z := replaceAt b "放置1" [("zones",.many .seq Deal.entryT [
    entry "J" "密谋+2" "暗置" "医院",entry "0" "禁止密谋" "暗置" "神社"])]
  let xs := values (← expr z 20 (.call "G6.落点" (Deal.seat "1")))
  check "同阵营占位" (xs.contains (pos "医院") && !xs.contains (pos "神社"))
  let openCards := [entry "J" "密谋+2" "明置" "医生",entry "0" "禁止密谋" "明置" "医生",
    entry "1" "友好+2" "明置" "医院",entry "2" "希望+1" "明置" "神社",entry "1" "希望+1" "手中"]
  let phantom := replaceAt b "增加" [("zones",.many .seq Deal.entryT openCards)]
  check "幻想承接版图" ((← expr phantom 26 (.call "G6.增加" (.lit (places [])))) ==
    counts [("幻想","友",2)])
  let q := replaceAt phantom "增加" [("loc",loc [("医生","医院")])]
  for ignored in [[],["医生"]] do
    let effect ← expr q 26 (.call "G6.增加" (.lit (places ignored)))
    let expected := if ignored.isEmpty then [] else [("医生","密",2)]
    check s!"禁密 {repr effect}" (effect == counts expected)
  let more := replaceAt q "增加" [("zones",.many .seq Deal.entryT
    (entry "1" "禁止密谋" "明置" "神社" :: openCards))]
  check "两张禁密失效" ((← expr more 26 (.call "G6.增加" (.lit (places [])))) == counts [("医生","密",2)])
  let after ← expr q 32 (.call "G6.回收" (.b true))
  check s!"回收 {repr after}" (values after == [entry "J" "密谋+2" "已用",entry "0" "禁止密谋" "手中",
    entry "1" "友好+2" "已用",entry "2" "希望+1" "除外",entry "1" "希望+1" "除外"])
  IO.println "G6 身份、附身覆盖、LL、幻想、禁附着、占位、禁密、零效果轮限牌、单希全部除外通过"

def text := V.key "文本"
def texts (xs : List String) := V.many .seq Casting.textT (xs.map text)
def calendar (key title a : String) : V := .many .seq Casting.dayT [
  .pair (.n 1) ((text title).pair ((text "").pair (.pair (.key "事件" key)
    (.pair (.key "当事人" a) (text "")))))]

def eventState (seed : State) (a : String) (xs : Row := [])
    (key := "FS.E3") (title := "失踪") : State :=
  replaceAt seed "七事件" ([("m",.key "模组" ((key.splitOn ".").headD "")),
    ("day",.n 1),("phase",text "7"),("leader",.just (.key "席" "0")),
    ("calendar",calendar key title a), ("loc",loc [(a,"医院")]), ("roleMap",roles [(a,"平民")])] ++ xs)

def registration (s : State) : IO (Occurrence.Instance × State) := do
  let n ← normal s
  check "301 判定" (n.node.point == 301)
  let [l] := n.labels | throw (IO.userError "判定非单选")
  let t ← act s n l
  let some instanceRow := Occurrence.instantiated n t | throw (IO.userError "301 登记")
  let brief := ("事件",[instanceRow.title, if instanceRow.hit then "发生" else "未发生"])
  for p in seats do
    let messages := (visible t p).drop (visible s p).length
    check "发生公告与保密" (messages.head? == some brief && messages.all (·.1 != "发生依据"))
  check "幕后发生依据" (((visible t "J").drop (visible s "J").length).any (·.1 == "发生依据") ==
    instanceRow.hit)
  return (instanceRow,t)

def eligibility (seed : State) : IO Unit := do
  let names := ["医生","大小姐","护士","职员"]
  let snapshotRows := [("loc",loc (names.map (·,"医院"))),("roleMap",roles (names.map (·,"平民"))),
    ("tokens",counts [("医生","不安",2),("护士","不安",3),("职员","不安",1)])]
  let mut eligible := []
  for a in names do
    let (r,t) ← registration (eventState seed a snapshotRows)
    let ok := ["医生","护士"].contains a
    check a (r.hit == ok && r.first == ok && r.actors == (if ok then [a] else []))
    for yes in [true,false] do
      let h := [Joint.View.mk "2" [("事件",["失踪",if yes then "发生" else "未发生"])] []]
      check ("公告正反 " ++ a) (fits h t == (yes == ok))
      if fits h t && yes then
        check "效果入口" ((← normal t).node.point == 310)
        eligible := eligible ++ [a]
  check "甲丙达标" (eligible == ["医生","护士"])
  IO.println "G8 甲医生、丙护士发生，乙大小姐、丁职员未发生。发生目标入效果 2/4，错误位首差 301 第一条"

def specials (seed : State) : IO Unit := do
  let r := [("roleMap",roles [("医生","强迫症")])]
  let (forced,_) ← registration (eventState seed "医生" r)
  let (banned,_) ← registration (eventState seed "医生" (r ++ [("eventBan",cards ["医生"])]))
  check "禁止优先" (forced.hit && !banned.hit)
  let (fake,_) ← registration (eventState seed "医生" [("tokens",counts [("医生","不安",2)])]
    "MZ.E3" "阴谋活动")
  check "真实名优先" (fake.key == "MZ.E3" && fake.title == "阴谋活动" && fake.hit)

def twins (seed : State) : IO Unit := do
  let (double,s) ← registration (eventState seed "临时工" [
    ("loc",loc [("临时工","都市"),("临时工？","都市")]),
    ("tokens",counts [("临时工","不安",1),("临时工？","不安",3)])])
  check "双临时工" (double.hit && double.actors == ["临时工","临时工？"] && double.total == 1 &&
    (values (field s "eventTracks")).length == 2)
  let (again,_) ← registration (replaceAt s "七事件"
    [("loop",.n 2),("inLoop",.many .seq .nat [])])
  check "跨轮日实例" (again.hit && !again.first && again.total == 2 && again.inLoop == 1 && again.loop == 2)

def crowd (seed : State) : IO Unit := do
  for x in [1,2] do
    let (group,_) ← registration (eventState seed "神社" [
      ("loc",loc [("医生","神社")]),("dead",cards ["医生"]),
      ("tokens",counts (if x == 1 then [] else [("神社","密",1)]))] "HSA.E5" "死者默示录")
    check "群众实尸实密" (group.actors.isEmpty && group.hit == (x == 2) &&
      group.zone == (if x == 2 then "神社" else "候场"))

def copies (seed : State) : IO Unit := do
  for (a,k) in [("黑猫",1),("教主",4)] do
    let (q,t) ← registration (eventState seed a [("tokens",counts [(a,"不安",3)])])
    let [track] := values (field t "eventTracks") | throw (IO.userError "轨数")
    let seg := values track
    check (a ++ " 段列") (q.hit && q.total == 1 && seg.length == k &&
      if k == 1 then seg == [.pair (.key "事件" "") (.n 0)] else seg.take 2 == seg.drop 2)
  IO.println "强制与禁止、MZ 真实键、双临时工、跨轮日、群众、黑猫空段、教主复制通过"

def hermitDomain (s : State) (want : Bool) : IO (Option Occurrence.Domain) := do
  let n ← normal s
  let [l] := n.labels | throw (IO.userError "仙人非单值自动判定")
  check "仙人判定位置" (n.node.point == 301 && l.mode == .auto)
  return Occurrence.constraint s l want

def hermitBoundary (seed : State) : IO Unit := do
  let a := "仙人"
  let one := [("extra.limit",V.just (.n 1))]
  let raised := eventState seed a one "MC.E8" "猎奇杀人"
  let positive ← hermitDomain raised true
  let negative ← hermitDomain raised false
  check "分数小于附加门槛" (positive == some [] && negative == some [⟨0,none⟩])
  let fake := eventState seed a (one ++ [("tokens",counts [(a,"不安",2)])]) "MZ.E3" "阴谋活动"
  check "公开名不能代替真实名" ((← hermitDomain fake true) == some [⟨0,some 2⟩])
  let forced := eventState seed a (one ++ [("roleMap",roles [(a,"强迫症")])])
  let banned := replaceAt forced "七事件" [("eventBan",cards [a])]
  let dead := eventState seed a (one ++ [("dead",cards [a])])
  for s in [forced,banned,dead,eventState seed "医生"] do
    for h in [true,false] do
      check "未决不得作空域" (← hermitDomain s h).isNone
  let (yes,_) ← registration forced
  let (noHit,_) ← registration banned
  check "应由正式 301 区分未决分支" (yes.hit && !noHit.hit)
  IO.println "实际 301 限度约束区分空域、无界域、未决，真实键、强制、禁令、死亡均通过"

def hermitOrigin (seed : State) : IO Unit := do
  let s := eventState seed "仙人" [
    ("loc",loc [("大人物","医院"),("仙人","都市")]),("territory",.just (area "都市")),
    ("roleMap",roles [("大人物","侦探"),("仙人","平民")]),("meter",.just (.n 0)),
    ("extra.limit",.just (.n 3)),("tokens",counts [("仙人","不安",1)])] "MC.E3" "前兆"
  let n ← normal s
  check "大人物侦探缺少选区" (n.node.point == 301 && n.labels.length == 2)
  for l in n.labels do
    let same := l.values == [area "都市"]
    check "非法选区" (same || l.values == [area "医院"])
    let positive := Occurrence.constraint s l true
    let negative := Occurrence.constraint s l false
    check "混用侦探原点" (if same then positive.isNone && negative.isNone
      else positive == some [⟨0,some 2⟩] && negative == some [⟨3,none⟩])
    let t ← act s n l
    let some r := Occurrence.instantiated n t | throw (IO.userError "侦探分支未登记")
    check "选区前后发生位不符" (r.hit == same)
    let h := atCut t
    let ordered := nextRows {} h s n
    check "提前丢弃侦探标签" (ordered.length == 2 && n.labels.all ordered.contains)
    check "301 排序开关串扰" (ordered == nextRows {events := false} h s n)
    if same then
      check s!"优先级 {repr (n.labels.map (Occurrence.priority s h))} 原始 {repr n.labels} 排序 {repr ordered}" (ordered.head? == some l && n.labels.head? != some l)
      let disagree := h.map fun v => if v.seat == "1" then
        {v with msgs := [("事件",["前兆","未发生"])]} else v
      let wrongTitle : Target := [⟨"0",[("事件",["错误","发生"])],[]⟩]
      check "首列排序代替多席或标题核验" ((search {} disagree s 1).hit.isNone &&
        (search {} wrongTitle s 1).hit.isNone)
    let on := search {} h s 1
    let off := search {events := false} h s 1
    check "侦探实际入口丢解" (on.hit == some t && off.hit == some t)
  IO.println "301 零槽侦探原点与领地取并，X=3 时未发生与强制发生分别可达，开关两侧均保留两标签"
  IO.println "发生目标下领地标签从第二移至第一，错公开名及第二席冲突均无命中"

def hermit (seed : State) : IO Unit := do
  let a := "仙人"
  let mut survivors := []
  for x in [0,1,2,3,1000000] do
    let atScore := fun (loop score : Nat) => eventState seed a [
      ("extra.limit",.just (.n x)),("loop",.n loop),("tokens",counts [(a,"不安",score)])]
    let some positive ← hermitDomain (atScore 1 2) true | throw (IO.userError "缺正区间")
    let some negative ← hermitDomain (atScore 2 1) false | throw (IO.userError "缺负区间")
    check "实际限度区间" (positive == [⟨0,some 2⟩] && negative == [⟨2,none⟩] &&
      Occurrence.together positive negative == [⟨2,some 2⟩])
    let (first,_) ← registration (atScore 1 2)
    let (next,_) ← registration (atScore 2 1)
    check "仙人限度" (first.hit == decide (x ≤ 2) && next.hit == decide (x ≤ 1))
    if first.hit && !next.hit then survivors := survivors ++ [x]
  check "跨轮未收窄" (survivors == [2])
  let domain := Occurrence.together (Occurrence.limit true 0 2) (Occurrence.limit false 0 1)
  check "无界限度" (domain == [⟨2,some 2⟩] && Occurrence.limit false 2 1 == [⟨0,none⟩] &&
    Occurrence.limit true 2 1 == [])
  IO.println "仙人同解释限度 0 至 2 交 2 至无穷得到 2，分数小于附加门槛时未发生域全体"
  hermitBoundary seed
  hermitOrigin seed

def effectTail (seed : State) : IO Unit := do
  for (key,pt) in [("七事件",300),("七调用",303)] do
    let s := replaceAt (eventState seed "AI") key [
      ("calendar",.many .seq Casting.dayT []),("callTitle",text "失踪"),
      ("occurred",.many .seq .nat [.n 1])]
    let n ← normal s
    let t ← go s pt
    check "空日或调用写入真实登记" ((Occurrence.instantiated n t).isNone &&
      field t "occurred" == field s "occurred" && visible t "0" == [])
    if pt == 303 then
      check "AI 调用" (field t "eventReal" == .b false && field t "firstHit" == .b false &&
        field t "eventActors" == cards ["AI"] && (← normal t).node.point == 310)
  let completed := V.many .seq (Casting.seqT Casting.textT) [texts ["事件","0"]]
  let base := replaceAt seed "七现象" [
    ("eventTitle",text "失踪"),("eventStart",.n 0),("completed",completed),("serial",.n 0)]
  let snap := fun (s u : State) => record s ⟨.auto,[]⟩ [] u.now u.pc
  for (change,doneFlag) in [(false,true),(true,true),(false,false)] do
    let s := if doneFlag then base else replaceAt base "七现象"
      [("completed",.many .seq (Casting.seqT Casting.textT) [])]
    let u := if change then replaceAt s "七现象" [("meter",.just (.n 1))] else s
    let trace := snap (snap (snap s s) u) s
    let t ← go trace 315
    let expected := if doneFlag && !change then [("无现象",["失踪"])] else []
    check "χ 完成与无现象" (seats.all (fun p => visible t p == expected))
  let interrupted := replaceAt seed "七返回" [("tailSegments",texts ["余"]),
    ("demands",texts ["失败"]),("eventTitle",text "失踪")]
  let x ← go interrupted 314
  let y ← go x 314
  let z ← go y 315
  check "余段中断" (field z "completed" == field seed "completed" &&
    visible z "0" == [] && (← normal z).node.key == "七步尾")
  IO.println "300 空日、303 AI 调用无实例，315 仅已完成且 χ 假发无现象，改后复原及中断均静默"

def pick (n : Normal) (name : String) (args : List String := []) : IO Label := do
  let l := Label.mk n.mode [.pair (text name) (texts args)]
  check s!"未找到 {name} {args}，原域 {repr n.labels}" (n.accepts l)
  return l

def friendly (seed : State) : IO Unit := do
  let s := replaceAt seed "六友好" [
    ("day",.n 1),("phase",text "6"),("leader",.just (.key "席" "0")),
    ("loc",loc [("医生","医院"),("护士","医院")]),("roleMap",roles [("医生","主谋"),("护士","平民")]),
    ("tokens",counts [("医生","友",2)])]
  let n ← normal s
  let l ← pick n "友好" ["医生","1","医院","","护士","-1"]
  let t ← act s n l
  let publicMsg : Msg := ("友好声明",["医生","1","护士"])
  let receipt : Msg := ("参数",["护士","-1"])
  let at0 := visible t "0"
  check s!"声明 {repr at0}" (at0 == [publicMsg,receipt] && visible t "1" == [publicMsg] &&
    visible t "2" == [publicMsg])
  check "私信或顺序错位" (!fits [⟨"0",[publicMsg,("参数",["护士","1"])],[]⟩] t &&
    !fits [⟨"0",[receipt,publicMsg],[]⟩] t && !fits [⟨"0",[publicMsg],[]⟩] t)
  let q ← normal t
  let reject ← act t q (← pick q "拒绝")
  let accept ← act t q (← pick q "接受")
  let refused := ("拒绝",["医生"])
  check s!"拒绝 {repr (visible reject "1")}" (seats.all fun p => visible reject p == visible t p ++ [refused])
  check "拒绝未保留次数" (field reject "friendUses" == field s "friendUses" &&
    field reject "friendRejected" != field s "friendRejected")
  check "接受错报" (seats.all fun p => visible accept p == visible t p)
  check "未拒当边只登记一次" ((values (field accept "friendUses")).length == 1 &&
    (values (field accept "completed")).length == 1)
  let retry ← go reject 48
  let again ← act retry (← normal retry) l
  check "重复公告" (visible again "0" == [publicMsg,receipt,refused,publicMsg,receipt])
  let mut finalState := accept
  for pt in [202,203,204,218,48] do finalState ← go finalState pt
  let menu ← normal finalState
  check "零效果仍应耗次" (field finalState "tokens" == field s "tokens" &&
    field finalState "friendUses" == field accept "friendUses" &&
    field finalState "completed" == field accept "completed" && !menu.accepts l)
  IO.println "⑥ 声明、仅 0 席方向私参、拒绝后重复公告、接受零效果仍扣次通过，私参和顺序首差在声明边"

/-- 局部代入分别检查已到强制后处理、未到后处理及同一事件的三种控制方。 -/
def resolutionOrder (seed : State) : IO Unit := do
  let use := ((card "医生").pair (.n 1)).pair ((area "医院").pair ((text "").pair (texts [])))
  let base := replaceAt seed "友好完成" [
    ("m",.key "模组" "WM"),("phase",text "5"),("day",.n 1),("activeUse",.just use),
    ("leader",.just (.key "席" "0")),("meter",.just (.n 1)),
    ("loc",loc [("医生","医院")]),("roleMap",roles [("医生","巫师")])]
  for demand in [[],["失败"],["主人公死亡"]] do
    let result ← go (replaceAt base "友好完成" [("demands",texts demand)]) 218
    let n ← normal result
    check "巫师强制揭示" (seats.all fun i => visible result i == [("揭示",["医生","巫师"])])
    check "巫师可选边" (if demand.isEmpty then n.node.point == 219 && n.labels.length == 2
      else n.node.key == "任意步尾" && field result "meter" == .just (.n 1))
  let lock := replaceAt base "拒绝判定" [
    ("m",.key "模组" "LL"),("phase",text "6"),("roleMap",roles [("医生","平民")]),
    ("x",.many .seq Casting.ruleT [.key "规则" "LL.R11"]),("letters",texts ["A","B","C"]),
    ("沟通",cards ["护士","男学生","女学生","AI","教主"])]
  let win ← go lock 201
  check "LL 未拒登记后锁胜" (field win "winners" == .many .seq Deal.seatT [.key "席" "1"] &&
    (values (field win "friendUses")).length == 1 && (values (field win "completed")).length == 1 &&
    (← normal win).node.key == "任意步尾")
  let early ← go (replaceAt win "七续" [("called",.b true)]) 314
  check "AI 余段中断" ((← normal early).node.key == "友好返回" &&
    field early "friendUses" == field win "friendUses")
  let ai := eventState seed "AI" [("meter",.just (.n 0)),
    ("loc",loc [("医生","都市"),("AI","都市")]),
    ("roleMap",roles [("AI","童谣"),("医生","平民")])] "AHR.E11" "隙间的阳光"
  for (phase,who) in [("5","J"),("6","0")] do
    for title in ["冲动杀人","次元断层","次元歪曲","空想事件","绝望之暗","遗失物","隙间的阳光"] do
      let called ← go (replaceAt ai "七调用" [("phase",text phase),("callTitle",text title)]) 303
      let n ← normal called
      check ("调用权 " ++ title) (n.mode == .pick [who])
      let some l := n.labels.head? | throw (IO.userError "缺调用参数")
      let r ← act called n l
      check "调用回执受众" ((visible r who).any (·.1 == "选择") &&
        !(visible r (if who == "J" then "0" else "J")).any (·.1 == "选择"))
      if title == "空想事件" || title == "次元歪曲" || title == "遗失物" then
        let t ← go (← go (← go r 311) 314) 314
        check ("子段权限 " ++ title) ((← normal t).mode == .pick [who])
  let real ← go (replaceAt ai "七调用" [("callTitle",text "隙间的阳光")]) 303
  check "⑦阳光仍由队长决定" ((← normal (replaceAt real "七段" [("called",.b false)])).mode == .pick ["0"])
  IO.println "巫师、锁胜登记、调用中断与 AI 内外层权限通过"

def murder (seed : State) : IO Unit := do
  let base := replaceAt seed "九参数" [
    ("day",.n 1),("phase",text "9"),("leader",.just (.key "席" "0")),
    ("loc",loc [("医生","医院"),("护士","医院")]),("roleMap",roles [("医生","杀人狂"),("护士","平民")])]
  for protectedCard in [true,false] do
    let token := if protectedCard then [("护士","护",1)] else []
    let s := replaceAt base "九参数" [("tokens",counts token)]
    let batch ← go s 508
    let t ← go batch 509
    check "强制请求" (field batch "deathRequests" != field s "deathRequests")
    check "受护与实死" (field t "dead" == cards (if protectedCard then [] else ["护士"]) &&
      field t "tokens" == counts [])
    let panel := if protectedCard then ["实物","护士","护","=","撤下",";"] else
      ["角色","护士","=","医院","死",";"]
    check s!"死亡结果 {repr (visible t "0")}" (seats.all fun p => visible t p == [("盘面",panel)])
  let virtual := replaceAt base "九参数" [("territory",.just (area "医院")),
    ("loc",loc [("大人物","都市"),("护士","医院")]),("roleMap",roles [("大人物","杀人狂")])]
  let n ← normal virtual
  let mut killed := []
  check "领地备选" (n.labels.length == 2)
  for l in choices [] virtual n do
    let t ← go (← act virtual n l) 509
    killed := killed ++ [field t "dead" == cards ["护士"]]
  check "漏掉领地虚位" (killed.contains true && killed.contains false)
  let servant := replaceAt base "九参数" [
    ("loc",loc [("从者","学校"),("大小姐","学校")]),("roleMap",roles [("从者","杀人狂"),("大小姐","平民")])]
  let t ← go (← go servant 508) 509
  check "从者替死" (field t "dead" == cards ["从者"])
  IO.println "⑨ 强制死亡受护、实死、从者替死各 1，虚位原点 2，分别实死和存活"

def optionalState (seed : State) : State :=
  replaceAt seed "五任意" [
    ("day",.n 1),("phase",text "5"),("leader",.just (.key "席" "0")),
    ("loc",loc [("大小姐","学校"),("医生","医院"),("护士","医院"),("职员","都市")]),
    ("roleMap",roles [("大小姐","主谋"),("医生","关键人物"),("护士","杀手"),("职员","传谣人")])]

def increment (s : State) (n : Normal) (a z : String) : IO State := do
  let mut t ← act s n (← pick n "能力" [a,"密",z,"学校"])
  for pt in [108,111,111,48] do
    t ← go t pt
  return t

def optional (seed : State) : IO Unit := do
  let s := optionalState seed
  let n ← normal s
  let a ← increment s n "大小姐" "学校"
  let b ← increment s n "FS.R6" ""
  check "同结果" (atCut a == atCut b && field a "tokens" == counts [("学校","密",1)])
  check "同盘遗漏耗次" (field a "completed" != field b "completed" &&
    (← normal a).labels != (← normal b).labels)
  let stop ← act s n (← pick n "结束")
  check "零次来源" ((← normal stop).node.key == "六强制")
  let full := replaceAt s "五任意" [("tokens",counts [("学校","密",3)])]
  let after ← increment full (← normal full) "FS.R6" ""
  check "满密静默消耗" (atCut full == atCut after && field full "completed" != field after "completed")
  IO.println "⑤ 局部完整序列 4 条，学校增密两来源、零次、满密静默，反查不合并耗次"

def onePower (s : State) (l : Label) : IO State := do
  let mut t ← act s (← normal s) l
  for pt in [108,111,111,48] do t ← go t pt
  return t

def orderCheck (seed : State) : IO Unit := do
  let s := replaceAt (optionalState seed) "五任意" [("m",.key "模组" "MZ"),
    ("loc",loc [("医生","学校"),("大小姐","学校"),("护士","学校")]),
    ("roleMap",roles [("医生","魔术师"),("大小姐","主谋"),("护士","平民")]),
    ("tokens",counts [("护士","不安",1)])]
  let n ← normal s
  let move ← pick n "能力" ["医生","移动","学校","护士","都市"]
  let add ← pick n "能力" ["大小姐","密","学校","护士"]
  let moved ← onePower s move
  check "移走后不应保留加密" (!(← normal moved).accepts add)
  let reversed ← onePower (← onePower s add) move
  check "反序可达" (field reversed "loc" == field moved "loc" &&
    field reversed "tokens" != field moved "tokens")
  IO.println "⑤ 先移走护士则无法加密，先加密再移走可达"

def memoryCheck (s t : State) (why : String) : IO Unit := do
  let h := atCut s
  let old : Memo := ⟨h,s,0,search {} h s 0,rfl⟩
  let cached := reuse (some old) h t 0
  check ("只看盘面 " ++ why) (atCut t == h && s != t && cached.val.hit == some t)
  let changed := reuse (some old) (perturb h) s 0
  check "复用错目标" changed.val.hit.isNone

def memory (seed : State) : IO Unit := do
  let s := optionalState seed
  let n ← normal s
  let a ← increment s n "大小姐" "学校"
  let b ← increment s n "FS.R6" ""
  memoryCheck a b "耗次"
  memoryCheck s (replaceAt s "五任意" [("keyDusk",.many .seq .nat [.n 1])]) "密钥到期"
  memoryCheck s (replaceAt s "五任意" [("frozenDeath",.pair (.many .set Casting.cardT [card "护士"])
    (.pair (.many .bag Casting.cardT []) (.b false)))]) "冻结"
  memoryCheck s (replaceAt s "九任意" []) "控制点"
  let r := fun (u : State) => record s ⟨.auto,[]⟩ [] u.now s.pc
  memoryCheck (r s) {r (replaceAt s "五任意" [("meter",.just (.n 1))]) with now := s.now} "过去值"
  let announce := fun title => Message.mk seats "事件" [title,"发生"]
  let msg := [announce "失踪",announce "自杀"]
  let l := record s ⟨.auto,[]⟩ msg s.now s.pc
  let r := record s ⟨.auto,[]⟩ msg.reverse s.now s.pc
  let h := atCut l
  let prev : Memo := ⟨h,l,0,search {} h l 0,rfl⟩
  check "公告错序" ((reuse (some prev) h r 0).val.hit.isNone && !fits h r)
  IO.println "后续复用实测拒绝耗次、延迟任务、冻结值、控制点、历史、目标或公告顺序不同的输入"

def mc (seed : State) : IO Unit := do
  for (key,title,a,gain) in [("MC.E8","猎奇杀人","医生",2),("MC.E8","猎奇杀人","黑猫",1),
      ("MC.E11","银色子弹","医生",0)] do
    let (r,t) ← registration (eventState seed a [("meter",.just (.n 1)),
      ("tokens",counts [(a,"不安",3)])] key title)
    check "MC 入口增量" (r.hit && field t "meter" == .just (.n (1+gain)))
    let cause ← expr t 315 (.call "G8.变化" (.b true))
    check "发生入口不是效果盘差" (cause == .b false)
  IO.println "MC 猎奇杀人、黑猫、银色子弹入口增量分别 2、1、0，均不计入效果 χ"

def cycleLocal (seed : State) : IO Unit := do
  let s := replaceAt seed "轮末" [("day",.n 1),("phase",text "轮末"),
    ("loc",loc [("医生","医院")]),("roleMap",roles [("医生","亲友")]),("dead",cards ["医生"])]
  let t ← go s 80
  check s!"轮末揭示 {repr (visible t "1")}" (seats.all fun p => visible t p ==
    [("同时",["揭示","失败"]),("揭示",["医生","亲友"]),("失败",[])] )
  check "同时公告只引用公开结果" ((visible t "1").all readable &&
    !readable ("同时",["揭示"]) && !readable ("同时",["盘面","幕后效果"]))
  check "保留揭示" (field t "oldFriends" == cards ["医生"])
  let u := replaceAt t "复原" [("loop",.n 2),("dueGrant",.b true),("phase",text "复原"),
    ("leader",.just (.key "席" "0"))]
  let dealt ← go u 6
  for p in seats do
    let messages := (visible dealt p).drop (visible t p).length
    check "授予与私有手牌" ((messages.filter (·.1 == "授予")).length == 3 &&
      (messages.filter (·.1 == "手牌")).length == 1 &&
      (messages.any (fun m => m.1 == "手牌" && m.2.contains "希望+1")))
  check "到期清空" (field dealt "dueGrant" == .b false && field dealt "oldFriends" == cards ["医生"])
  IO.println "局部 80 亲友揭示与失败同批，6 到期授牌每席看到三条公开授予和本人手牌，保留旧揭示"

def cross (j : Lean.Json) : IO Unit := do
  let labels : List Lean.Json ← IO.ofExcept (j.getObjValAs? _ "labels")
  let h ← target j
  let mut s ← seedOf j
  let mut i := 0
  let mut inst := []
  for raw in labels do
    let n ← normal s
    let l ← IO.ofExcept (Protocol.parseLabel n raw)
    let t ← act s n l
    i := i+1
    check s!"跨轮正式发布第 {i} 边" (fits h t)
    if n.node.point == 20 then check "跨轮实例" ((choices h s n).contains l)
    if n.node.point == 301 then
      let some r := Occurrence.instantiated n t | throw (IO.userError "跨轮未登记")
      inst := inst ++ [(r.loop,r.day,r.total,r.first)]
    if i == 60 then check "正常交替" (n.node.point == 46 &&
      field t "leader" == .just (.key "席" "1") && field t "phase" == text "9")
    if i == 68 then check "关键人物死时" ((visible t "0").getLast? == some ("失败",[]))
    if i == 72 then check "提前轮末" (field t "day" == .n 1 && field t "phase" == text "轮末")
    if i == 75 then check "快照" (n.node.point == 82 && field t "prevDead" == cards ["医生"])
    if i == 78 then check "换轮复原" (n.node.point == 6 && field t "loop" == .n 2 &&
      field t "completed" == .many .seq (Casting.seqT Casting.textT) [] && field t "dead" == cards [] &&
      field t "occurred" == .many .seq .nat [.n 1] && field t "inLoop" == .many .seq .nat [] &&
      field t "prevDead" == cards ["医生"] && field t "hasPrev" == .b true)
    s := t
  check "跨轮全列" (exactView h s && i == 161 && inst == [(1,1,1,true),(2,1,2,false)])
  IO.println "FS 合法跨轮 161 边，60 正常交替、68 失败、72 提前轮末、75 快照、78 复原，同日发生序号 1 和 2"

end StageCases
def main (args : List String) : IO Unit := do
  let fixture ← StageCases.read "same"
  let seed ← StageCases.seedOf fixture
  if args.isEmpty || args.contains "local" then
    StageCases.cycleLocal seed
    StageCases.mc seed
    StageCases.memory seed
  if args.isEmpty || args.contains "cross" then StageCases.cross (← StageCases.read "cross")
  if args.isEmpty || args.contains "powers" then
    StageCases.friendly seed
    StageCases.resolutionOrder seed
    StageCases.murder seed
    StageCases.optional seed
    StageCases.orderCheck seed
  if args.isEmpty || args.contains "events" then
    StageCases.eligibility seed
    StageCases.specials seed
    StageCases.twins seed
    StageCases.crowd seed
    StageCases.copies seed
    StageCases.hermit seed
    StageCases.effectTail seed
  if args.isEmpty || args.contains "cards" then
    StageCases.placement seed
    StageCases.witness fixture
