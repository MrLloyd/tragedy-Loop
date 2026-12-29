import Rules.Round

/-! 数学场景与引擎规格的局部代入。只构造冻结入口，后继一律求正式装配。 -/
namespace ReviewScenarios
open Rule
def c := V.key "卡"
def z := V.key "区域"
def r := V.key "身份"
def t := V.key "文本"
def seq := V.many .seq
def cards (xs : List String) := seq Casting.cardT (xs.map c)
def texts (xs : List String) := seq Casting.textT (xs.map t)
def marked (xs : List (String × String × Nat)) :=
  seq Deal.countT (xs.map fun (a,k,n) => .pair (.pair (.key "位置" a) (.key "种类" k)) (.n n))
def auto : Machine.Label := ⟨.auto,[]⟩
def choice (p : List String) (name : String) (args : List String) : Machine.Label :=
  ⟨.pick p,[(t name).pair (texts args)]⟩
def ok (pass : Bool) (msg : String) : IO Unit := unless pass do throw (IO.userError msg)
def expect (name : String) (got want : V) : IO Unit :=
  ok (got == want) s!"{name} 首差，预期 {repr want}，实际 {repr got}"
def see (s : Machine.State) (k : String) := IO.ofExcept (need k (s.now.lookup k))
def check (s : Machine.State) (k : String) (v : V) : IO Unit := do expect k (← see s k) v
def put (s : Machine.State) (items : Row) := {s with
  now := items.foldl (fun row (k,v) => overwrite row k v) s.now}
def pc (key : String) : Control.Cursor := .live (.run ⟨key,[]⟩) []
def step (s : Machine.State) (input := auto) := IO.ofExcept (Machine.step Round.program s input)
def val (s : Machine.State) (e : E) :=
  IO.ofExcept (eval Round.program.library (restrict Round.program.schema 310 (Machine.snapshot s)) [] e)
def board (seed : Machine.State) (k m y : String) (xs : List (String × String × String)) :=
  let face := fun u => (r u).pair (.null Casting.roleT)
  let q := [("phase",t "7"),("m",.key "模组" m),("leader",.just (.key "席" "0")),
    ("y",.key "规则" y),("x",seq Casting.ruleT []),("day",.n 1),("loop",.n 1),
    ("roster",seq Casting.castT (xs.map fun (a,u,o) => (c a).pair
      (.pair (.just (face u)) (.pair (.just (z o)) (seq Casting.sourceT []))))),
    ("loc",seq Deal.locT (xs.map fun (a,_,o) => (c a).pair (z o))),
    ("roleMap",seq Casting.ordT (xs.map fun (a,u,_) => (c a).pair (face u)))]
  {put seed q with pc := pc k}
def scheduled (s : Machine.State) (key title who : String) :=
  put s [("calendar",seq Casting.dayT [.pair (.n 1) ((t title).pair ((t "").pair
    (.pair (.key "事件" key) (.pair (.key "当事人" who) (t "")))))])]
def advance (s : Machine.State) (target : String) : IO Machine.State := do
  let mut q := s
  let mut seen := []
  while q.pc != pc target do
    let .live (.run f) _ := q.pc | throw (IO.userError ("未抵达"++target))
    ok (!seen.contains f.address) ("局部路径循环 "++f.address)
    seen := f.address::seen
    q ← step q
  return q

def opening (seed : Machine.State) : IO Unit := do
  let f := board seed "轮初强制" "BTX+" "BTX+.R2" [("女学生","因果残片","学校")]
  let f := put f [("loops",.n 3),("prevLoc",← see f "loc"),("prevTokens",marked [("女学生","友",2)])]
  for (loop,gone,giveH,giveJ) in [(1,false,false,false),(2,false,true,false),(2,true,false,true)] do
    let q := put f [("loop",.n loop),("hasPrev",.b (loop > 1)),("prevDead",cards (if gone then ["女学生"] else []))]
    expect "因果残片" (← val q (Casting.expr "G6.授予")) (.pair (.b giveH) (.b giveJ))
    let .many _ _ dealt ← val q (Casting.expr "G6.发牌") | throw (IO.userError "发牌")
    for p in ["J","0","1","2"] do
      let extra := dealt.filter fun v => match v with
        | .pair (.pair (.key _ owner) (.pair (.key _ name) _)) (.pair (.key _ "手中") _) =>
          owner == p && name == if p == "J" then "绝望+1" else "希望+1"
        | _ => false
      ok (extra.length == if (if p == "J" then giveJ else giveH) then 1 else 0) s!"授牌 {p}/{loop}/{gone}"
  for (m,initial) in [("MZ",false),("LL",false),("AHR",true)] do
    let q := board seed "轮初强制" m (m++".R2") [("女学生","平民","学校")]
    expect "不增补十周年" (← val q (Casting.expr "G6.授予")) (.pair (.b false) (.b initial))
  IO.println "数学 6、29 与附加代入通过"

/-- 局部冻结入口。只切换死者身份、军人保护和独立轮末条件。 -/
def publicDeaths (seed : Machine.State) : IO Unit := do
  let hospital := fun (role : String) (plot : Nat) (alone protectedHero school : Bool) =>
    let zone := if alone then "都市" else "医院"
    let s := board seed "七事件" "FS" "FS.R2" [("医生",role,"医院"),("护士","平民",zone)]
    let tokens := [("医生","不安",5)] ++ (if plot == 0 then [] else [("医院","密",plot)]) ++
      (if school then [("学校","密",2)] else [])
    scheduled (put s [("tokens",marked tokens),("soldier",.b protectedHero)]) "FS.E2" "医院事故" "医生"
  let view := fun (s : Machine.State) i => s.log.flatMap fun e => Machine.project i e.messages
  let seats := ["0","1","2"]
  for (plot,alone,expected) in [(0,false,["事件","无现象"]),(1,true,["事件","盘面"]),
      (1,false,["事件","盘面"])] do
    let s ← advance (hospital "平民" plot alone false false) "七步尾"
    ok (seats.all fun i => (view s i).map Prod.fst == expected) "零或单条盘面不另发同时消息"
    check s "dead" (cards (if plot == 0 then [] else if alone then ["医生"] else ["医生","护士"]))
  for school in [false,true] do
    let key ← advance (hospital "关键人物" 2 false false school) "轮末"
    let plain ← advance (hospital "平民" 2 false false school) "轮末"
    check key "demands" (texts ["主人公死亡","失败"])
    check plain "demands" (texts ["主人公死亡"])
    ok ((view key "J").contains ("幕后效果",["医生/关键人物/失败"])) "J 私报丢失"
    let keyEnd ← step key
    let plainEnd ← step plain
    for i in seats do
      ok (view key i == view plain i && view keyEnd i == view plainEnd i) "公示泄露关键人物"
      let results := view key i
      ok (results.map Prod.fst == ["事件","同时","盘面","主人公死亡","盘面"] &&
          results[1]? == some ("同时",["盘面","主人公死亡"])) "主死公告和盘面未同组"
      ok ((view keyEnd i).drop results.length == if school then [("失败",[])] else []) "独立轮末失败"
    let protectedEnd ← advance (hospital "关键人物" 2 false true school) "奖励"
    check protectedEnd "demands" (texts ["失败"])
    ok (seats.all fun i => (view protectedEnd i).map Prod.fst == ["事件","盘面","失败","盘面"])
      "军人防止主死时仍报死时失败，独立轮末不重复"
  IO.println "F4 三席零、单、多现象，关键人物隐私，军人保护和独立轮末通过"

def events (seed : Machine.State) : IO Unit := do
  let e := board seed "七事件" "FS" "FS.R2"
    [("医生","平民","医院"),("护士","平民","医院"),("AI","平民","都市")]
  let e := scheduled (put e [("tokens",marked [("医生","不安",5),("医院","密",2)])]) "FS.E2" "医院事故" "医生"
  for invoked in [false,true] do
    let s := if invoked then put {e with pc:=pc "七调用"} [("callTitle",t "医院事故")] else e
    let after ← step (← step (← step s))
    check after "dead" (cards ["医生","护士"])
    check after "demands" (texts ["主人公死亡"])
    check after "occurred" (seq .nat (if invoked then [] else [.n 1]))
    let q ← advance after (if invoked then "友好续成" else "轮末")
    if invoked then
      check q "completed" (seq Joint.strings [])
      ok (!q.log.any fun it => it.messages.any (·.kind == "事件")) "调用产生公告"
  let shielded := board seed "七事件" "FS" "FS.R2"
    [("医生","平民","医院"),("大小姐","平民","医院"),("从者","平民","医院")]
  let s := scheduled (put shielded [("tokens",marked [("医生","不安",4),("医院","密",2),("从者","护",1)]),
    ("protection",cards ["大小姐"])]) "FS.E2" "医院事故" "医生"
  let q ← step (← step (← step s))
  let .many _ _ ds ← see q "dead" | throw (IO.userError "尸体")
  ok (ds.length == 2 && ds.contains (c "医生") && ds.contains (c "从者")) "双请求耗护"
  check q "tokens" (marked [("医生","不安",4),("医院","密",2)])
  check q "demands" (texts ["主人公死亡"])
  let m := board seed "七事件" "MZ" "MZ.R1" [("医生","平民","医院"),("AI","主谋","都市")]
  let m := scheduled (put m [("tokens",marked [("医生","不安",5)])]) "MZ.E3" "自杀" "医生"
  let begun ← step m
  check begun "eventKey" (.key "事件" "MZ.E3")
  let some row := begun.log.getLast? | throw (IO.userError "公告")
  for seat in ["0","1","2"] do
    ok (Machine.project seat row.messages == [("事件",["自杀","发生"])]) "假名泄漏"
  let q ← advance begun "七步尾"
  check q "dead" (cards [])
  let ai ← step (put {m with pc:=pc "七调用"} [("callTitle",t "自杀")])
  check ai "eventKey" (.key "事件" "MZ.E8")
  let h := board seed "七事件" "HSA" "HSA.R1" [("医生","平民","医院")]
  for count in [0,1] do
    let h := scheduled (put h [("tokens",marked (if count == 0 then [] else [("医院","密",1)])),
      ("dead",cards ["医生"])]) "HSA.E5" "死者默示录" "医院"
    let q ← step h
    check q "occurred" (seq .nat (if count == 1 then [.n 1] else []))
    check q "loc" (← see h "loc")
    check q "dead" (cards ["医生"])
  let wm := board seed "七事件" "WM" "WM.R1" [("医生","平民","医院")]
  let wm := scheduled (put wm [("tokens",marked [("医生","不安",5)]),("meter",.just (.n 0)),
    ("loop",.n 2)]) "WM.E7" "灭绝之火" "医生"
  for before in [false,true] do
    let p := put wm [("occurred",seq .nat (if before then [.n 1] else []))]
    let q ← advance p "七步尾"
    check q "dead" (cards (if before then [] else ["医生"]))
    check q "demands" (texts (if before then [] else ["主人公死亡"]))
    check q "occurred" (seq .nat (if before then [.n 1,.n 1] else [.n 1]))
    ok ((q.log.any fun it => it.messages.any (·.kind == "无现象")) == before) "首次差分"
  IO.println "数学 20–22、25、27 与引擎 8、17 通过"

def seat := V.key "席"
def site := V.key "位置"
def shown (p k a : String) := ((seat p).pair ((V.key "牌" k).pair (.n 1))).pair
  ((V.key "牌区" "明置").pair (.just (site a)))

def countTest (seed : Machine.State) : IO Unit := do
  let doctor := Casting.card "医生"
  let token := marked [("医生","希",1),("医生","绝",1)]
  let q := board seed "减少提交" "BTX" "BTX.R2" [("医生","平民","医院")]
  let s := put q [("phase",t "4"),("tokens",token),("removes",marked [("医生","友",1)])]
  expect "友" (← val s (Stock.friendly doctor)) (.n 1)
  expect "不安" (← val s (Stock.uneasy doctor)) (.n 1)
  expect "密" (← val s (Stock.localPlot doctor)) (.n 0)
  expect "无视" (← val s (Friendly.immunity doctor).first) (.b false)
  expect "扣友" (← val s (Casting.expr "G3.收支")) token
  let endState ← step s
  check endState "tokens" token
  let some msg := endState.log.getLast? | throw (IO.userError "减少")
  ok msg.messages.isEmpty "实际未减少而公告"
  let entries := seq Deal.entryT [shown "J" "密谋+1" "医生",shown "0" "禁止密谋" "医生",shown "1" "禁止密谋" "医生"]
  for (m,n,expected) in [("BTX",0,1),("WM",2,1),("WM",3,0)] do
    let x := put q [("m",.key "模组" m),("meter",if n == 0 then .null .nat else .just (.n n)),("zones",entries)]
    let v ← val x (.call "G6.增加" (.lit (seq Deal.placeT [])))
    expect "禁密" v (marked (if expected == 0 then [] else [("医生","密",expected)]))
  IO.println "数学 24、26 与引擎 10 通过"

def curse (seed : Machine.State) : IO Unit := do
  for (name,shield,finish) in [("平民",false,false),("平民",true,false),("关键人物",false,true)] do
    let q := board seed "九强制" "HSA" "HSA.R2" [("UP主",name,"远方")]
    let s := put q [("phase",t "9"),("attached",seq Deal.placeT [site "UP主"]),
      ("tokens",marked (if shield then [("UP主","护",1)] else []))]
    let q ← advance s (if finish then "九步尾" else "九参数")
    check q "attached" (seq Deal.placeT [site (if finish then "UP主" else "库存")])
    check q "dead" (cards (if shield then [] else ["UP主"]))
    check q "tokens" (marked [])
  IO.println "引擎 14 和 Q2 通过"

def useOf (who : String) (n : Nat) (area later : String) (args : List String) :=
  V.just (((c who).pair (.n n)).pair ((z area).pair ((t later).pair (texts args))))
def moves (seed : Machine.State) : IO Unit := do
  let setup := fun role => put (board seed "友好完成" "AHR" "AHR.R2"
    [("刑警",role,"都市"),("职员","平民","都市")]) [("phase",t "6"),("meter",.just (.n 1)),
    ("activeUse",useOf "刑警" 2 "都市" "" ["职员"]),("tokens",marked [("刑警","友",5),("刑警","密",1)])]
  for (role,dead) in [("提线木偶",["刑警"]),("爱丽丝",[]),("童谣",["职员"])] do
    let s := setup role
    let q ← advance s "任意步尾"
    check q "world" (.b true)
    check q "meter" (.just (.n 1))
    check q "dead" (cards dead)
    if role == "爱丽丝" then
      expect "爱丽丝" (← val q (Stock.count (Casting.card "职员") "希")) (.n 1)
  for n in [0,1,2] do
    let mut s := put (setup "平民") [("meter",.just (.n 0))]
    for _ in [:n] do
      let q := put {s with pc := pc "友好完成"} [("activeUse",useOf "刑警" 2 "都市" "" ["职员"])]
      s ← advance q "任意步尾"
    check s "world" (.b (n > 0))
    let q ← advance (put {s with pc:=pc "九强制"} [("phase",t "9")]) "九参数"
    check q "meter" (.just (.n (min n 1)))
  IO.println "数学 28、36 和附加身份通过"
def lockAndJoint (seed : Machine.State) : IO Unit := do
  let contacts := ["巫女","妹妹","刑警","职员","男学生","女学生"]
  let q := board seed "五任意" "LL" "LL.R1" (contacts.map (·,"平民","学校"))
  let s := put q [("phase",t "5"),("letters",texts ["B","C","A"]),("沟通",cards contacts),
    ("x",seq Casting.ruleT [.key "规则" "LL.R11"])]
  let sixth ← step s (choice ["J"] "结束" [])
  check sixth "phase" (t "6")
  check sixth "winners" (seq Deal.seatT [seat "0"])
  let stop ← step sixth
  let menu ← IO.ofExcept (Machine.enabled Round.program stop)
  ok menu.isEmpty "锁胜仍可行动"
  let q := board seed "七段" "LL" "LL.R1"
    [("临时工","平民","学校"),("临时工？","平民","学校"),("男学生","平民","学校"),("女学生","平民","学校")]
  let tracks := List.replicate 2 (seq Event.stageT [(V.key "事件" "LL.E2").pair (.n 1)])
  let q := put q [("eventActors",cards ["临时工","临时工？"]),("eventKey",.key "事件" "LL.E2"),
    ("eventTracks",seq Event.planT tracks),("eventAgents",seq (.opt Deal.seatT) [.just (seat "0"),.just (seat "2")])]
  let opts ← IO.ofExcept (Machine.enabled Round.program q)
  ok (opts.length == 16) s!"代理同时选域 {opts.length}"
  let q ← step q (choice ["0","2"] "事件参数" ["0","女学生",";","2","男学生",";"])
  let some msg := q.log.getLast? | throw (IO.userError "代理选择")
  for p in ["J","0","1","2"] do
    let got := (Machine.project p msg.messages).filter (·.1 == "选择")
    let want := if p == "0" then [("选择",["女学生"])] else if p == "2" then [("选择",["男学生"])] else []
    ok (got == want) s!"代理收据 {p} {got}"
  IO.println "数学 31 与引擎 16 通过"

def reselect (seed : Machine.State) : IO Unit := do
  let q := board seed "友好复活" "BTX" "BTX.R1"
    [("仙人","平民","医院"),("医生","平民","医院"),("护士","平民","神社")]
  for (origin,manual) in [("医生",false),("护士",true)] do
    let q := put q [("phase",t "6"),("dead",cards ["医生","护士"]),
      ("activeUse",useOf "仙人" 1 "神社" origin ["医院"])]
    let opts ← IO.ofExcept (Machine.enabled Round.program q)
    let expected := if manual then choice ["0"] "复活" ["医生"] else auto
    ok (opts == [expected]) "单人补选"
    let q ← step q expected
    let some msg := q.log.getLast? | throw (IO.userError "复活收据")
    for p in ["0","1","2","J"] do
      let want := if p == "0" && manual then [("选择",["医生"])] else []
      ok (Machine.project p msg.messages == want) "空消息增加观察"
    check q "revived" (cards ["医生"])
  IO.println "引擎 6 通过"
def negative (seed : Machine.State) : IO Unit := do
  let showMsg := Flow.grantOne (Deal.msg Deal.seats "测试" (Deal.fields [Casting.txt "公开"]))
  let make := fun dest ms => Flow.std "首队长" 1 [] ms (Flow.next dest) (talk := History.people)
  let p := fun nodes => {Round.program with nodes := nodes}
  let empty := Flow.std "首队长" 1 [] Flow.silent (Flow.next "轮前")
     (.select History.people (.empty .seq Deal.seatT)) "leader" History.people
  let .error reason := Machine.enabled (p [empty]) seed | throw (IO.userError "非终局空域通过")
  ok (reason == "首队长 非终局空域") reason
  let a := make "轮前" Flow.silent
  for (b,output) in [(make "轮初强制" Flow.silent,false),(make "轮前" showMsg,true)] do
    let l ← IO.ofExcept (Machine.step (p [a]) seed auto)
    let r ← IO.ofExcept (Machine.step (p [b]) seed auto)
    ok (l.now == r.now && (l.pc == r.pc) == output) "冲突后继样本"
    let some x := l.log.getLast? | throw (IO.userError "左样本")
    let some y := r.log.getLast? | throw (IO.userError "右样本")
    ok ((x.messages != y.messages) == output) "冲突消息样本"
    let .error issue := Machine.step (p [a,b]) seed auto | throw (IO.userError "自动分支重合通过")
    ok (issue == "首队长 同时命中互斥分支") issue
  IO.println "数学 3、4 及引擎 22 的空域和两类歧义均拒绝"
def route (seed : Machine.State) : IO Unit := do
  for (module,slot) in [("FS",0),("WM",3),("WM",4),("WM",5)] do
    for remaining in [0,1] do
      for failed in [false,true] do
        for d in [0,1] do
          let s := board seed "分流" module (module++".R1") [("医生","平民","医院")]
          let s := put s [("d",.just (.n d)),("loops",.n (remaining+1)),("phase",t "轮末"),
            ("meter",if module == "WM" then .just (.n slot) else .null .nat),
            ("demands",texts (if failed then ["失败"] else []))]
          let expected := if !failed then "胜利" else if remaining > 0 && slot < 4 then "下一轮"
            else if d == 1 then "决战准备" else "J胜"
          expect "轮末分流" (← val s (Casting.expr "G11.轮末分流")) (t expected)
          let q ← step s
          if expected == "下一轮" then
            check q "loop" (.n 2)
            ok (q.pc == pc "商议") "未续轮"
          else if expected == "决战准备" then
            ok (q.pc == pc expected) "未进决战"
          else
            let .finish first rest := q.pc | throw (IO.userError "未终局")
            let target := if failed then ["J"] else ["0","1","2"]
            ok (first::rest == target) "终局胜者"
  IO.println "数学 14、15、16 与引擎 18 的 32 组分流通过"
def state (seed : Machine.State) (m role : String) (n := 0) :=
  let q := board seed "五任意" m (m++".R1")
    [("医生",role,"医院"),("护士","关键人物","医院"),("男学生","平民","医院")]
  put q [("phase",t "5"),("meter",.just (.n n)),("days",.n 3),("day",.n 3),("loops",.n 3)]
def ruleUse (s : Machine.State) (key : String) :=
  put s [("y",.key "规则" key)]
def on (s : Machine.State) (tokens : List (String × String × Nat)) :=
  put s [("tokens",marked tokens)]
def ev (s : Machine.State) (k : String) := val s (Casting.expr k)
def array (v : V) : IO (List V) := do
  let .many _ _ items := v | throw (IO.userError s!"非列 {repr v}")
  return items
def has (v t : V) (why : String) : IO Unit := do
  ok ((← array v).contains t) s!"{why} 未含 {repr t}，实得 {repr v}"

def endings (seed : Machine.State) : IO Unit := do
  let all := ["医生","护士","男学生","女学生","职员","教师","妹妹"]
  for yes in [false,true] do
    let n := if yes then 2 else 1
    for (key,k) in [("FS.R1","主谋"),("BTX.R2","魔女"),("BTX+.R2","魔女"),("WM.R2","魔女"),("LL.R3","魔女"),
        ("FS.R2","学校"),("BTX.R4","神社"),("BTX+.R4","神社"),("MZ.R4","神社"),
        ("BTX.R1","关键人物"),("BTX+.R1","关键人物"),("LL.R1","关键人物"),("MZ.R2","忍者")] do
      let place := if ["学校","神社"].contains k then k else if ["忍者","关键人物"].contains k then "医生" else "医院"
      let q := state seed ((key.splitOn ".").headD "") (if ["学校","神社"].contains k then "平民" else k)
      let q := put (ruleUse q key) [("dead",cards (if k == "忍者" then ["医生"] else []))]
      let result ← ev (on q [(place,"密",n)]) "G9.轮末依据"
      expect key result (texts (if yes then [key] else []))
    for (key,incident,title) in [("BTX.R3","BTX.E6","蝴蝶效应"),("BTX+.R3","BTX+.E8","蝴蝶效应"),
        ("AHR.R1","AHR.E9","遗失物"),("AHR.R1","AHR.E10","遗言"),
        ("LL.R4","LL.E2","代行者"),("LL.R4","LL.E10","遗言")] do
      let s := ruleUse (state seed ((key.splitOn ".").headD "") "平民") key
      let s := scheduled (put s [("inLoop",seq .nat (if yes then [.n 1] else []))]) incident title "医生"
      expect key (← ev s "G9.轮末依据") (texts (if yes then [key] else []))
    for key in ["MZ.R3","MZ.R8","MC.R1","MC.R2","MC.R5","MC.R10","WM.R1","WM.R3","WM.R4","WM.R5",
        "AHR.R4","AHR.R5"] do
      let m := (key.splitOn ".").headD ""
      let q := board seed "轮末" m key (all.map (·,"平民","医院"))
      let ex := match key with
        | "MC.R1" => n+1
        | "MC.R2" => 3-n
        | "AHR.R4" => 2-n
        | _ => 2
      let ns := match key with
        | "MZ.R8" => n-1
        | "AHR.R5" => n+1
        | "WM.R3" => n
        | _ => 0
      let q := put q [("raises",.b yes),("loop",.n (if key == "AHR.R5" then 4 else 3)),
        ("meter",.just (.n ex)),("dead",cards (all.take ns)),("revealed",seq (.pair Casting.cardT Casting.roleT)
        [(c "护士").pair (r (if yes then "魔术师" else "平民"))])]
      let q := on q ([("学校","密",n),("神社","密",n),("医生","不安",n+10)] ++
        (all.take (n+3)).map (·,"密",1))
      expect key (← ev q "G9.轮末依据") (texts (if yes then [key] else []))
    for (m,u) in [("FS","亲友"),("MC","亲友"),("WM","巫师"),("AHR","爱丽丝")] do
      let q := ruleUse (state seed m u) (m++".R6")
      let s := put q [("dead",cards (if yes then ["医生"] else []))]
      expect u (← ev s "G9.轮末依据") (texts (if yes then ["医生/"++u] else []))
  IO.println "轮末各条件的正反代入通过，AHR.R3 另取制作来源历史"
def loc (xs : List (String × String)) := seq Deal.locT (xs.map fun (a,b) => (c a).pair (z b))
def die (targets : List String) :=
  V.pack .bag Death.requestTy (targets.map fun a =>
    (V.n 0).pair (if a == "主人公" then .null Casting.cardT else .just (c a)))
def action (s : Machine.State) (phase owner key zone : String) (params : List String)
    (gains : List (String × String × Nat) := []) (losses : List (String × String × Nat) := [])
    (deaths : List String := []) (movements : List (String × String) := []) (failure := false) : IO Unit := do
  let q := put s [("phase",t phase)]
  let label := (t "能力").pair (texts ([owner,key,zone] ++ params))
  let stamp := (← see q "day").pair ((t phase).pair ((t owner).pair (t key)))
  let payload := (marked gains).pair ((marked losses).pair ((loc movements).pair
    ((loc []).pair ((die deaths).pair (.b failure)))))
  let text := s!"{owner}/{key}/{params}"
  let menu ← ev q "G12.J任意"
  has menu (label.pair (stamp.pair payload)) text
  let declared ← val q (.call "G12.声明" (.lit label))
  expect text declared (stamp.pair payload)
def powers (seed : Machine.State) : IO Unit := do
  for m in ["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"] do
    let q := state seed m "传谣人"
    action q "5" "医生" "不安" "医院" ["护士"] [("护士","不安",1)]
  for (m,u) in [("FS","主谋"),("BTX","主谋"),("BTX+","主谋"),("MZ","主谋"),("MC","主谋"),
      ("WM","深潜者"),("WM","无面者"),("AHR","主谋"),("LL","主谋"),("LL","怪杰")] do
    let q := state seed m u 2
    for p in ["医院","医生","护士"] do
      action q "5" "医生" "密" "医院" [p] [(p,"密",1)]
  for (m,u) in [("BTX","不安定因子"),("BTX+","不安定因子"),("MZ","不安定因子"),
      ("LL","不安定因子"),("WM","无面者"),("LL","怪杰")] do
    let q := on (state seed m u 1) [("学校","密",2)]
    action q "5" "医生" "不安" "医院" ["护士"] [("护士","不安",1)]
  for m in ["WM","MC"] do
    for k in ["密","不安"] do
      action (state seed m "偏执狂") "5" "医生" "偏执狂" "医院" ["医生",k] [("医生",k,1)]
  for k in ["友","不安"] do
    action (state seed "AHR" "童谣") "5" "医生" "童谣" "医院" ["护士",k] [("护士",k,1)]
  action (state seed "AHR" "布道者") "5" "医生" "友" "医院" ["护士"] [("护士","友",1)]
  let tell := on (state seed "AHR" "叙述者" 1) [("护士","密",1)]
  action tell "5" "医生" "移交" "医院" ["护士","男学生","密"] [("男学生","密",1)] [("护士","密",1)]
  let shift := on (state seed "MZ" "魔术师") [("护士","不安",1)]
  for z' in ["神社","都市"] do
    action shift "5" "医生" "移动" "医院" ["护士",z'] (movements := [("护士",z')])
  for key in ["FS.R6","BTX.R11","BTX+.R11","WM.R9","LL.R7","MZ.R6","HSA.R9"] do
    let hasTrait := key == "HSA.R9"
    let q := state seed ((key.splitOn ".").headD "") (if hasTrait then "狼人" else "不安定因子")
    let q := on (ruleUse q key) (if hasTrait then [("医生","绝",1)] else [])
    action q "5" key "密" "" ["医院"] [("医院","密",1)]
  IO.println "第五阶段身份与规则，标签、限次键及完整请求通过"

def ninth (seed : Machine.State) : IO Unit := do
  for (m,u) in [("FS","杀手"),("BTX","杀手"),("BTX+","杀手"),("MC","杀手"),("HSA","吸血鬼"),
      ("HSA","梦魇"),("LL","杀手"),("MZ","忍者")] do
    let q := on (state seed m u) [("护士","密",2),("医生","密",4)]
    action q "9" "医生" "杀害" "医院" ["护士"] (deaths := ["护士"])
    if u == "杀手" then action q "9" "医生" "主死" "医院" [] (deaths := ["主人公"])
  for (m,u) in [("BTX","求爱者"),("BTX+","求爱者"),("HSA","求爱者"),("HSA","吸血鬼"),
      ("HSA","梦魇"),("HSA","狼人"),("AHR","次元旅者"),("AHR","童谣")] do
    let marks := if u == "次元旅者" then [] else [("医生","密",1),("医生","护",1),("医生","友",1),("医生","不安",3)]
    let q := on (state seed m u) (marks ++ [("护士","密",3),("医院","密",1)])
    let q := scheduled (put q [("day",.n 1),("days",.n 1),("inLoop",seq .nat [.n 1]),
      ("dead",cards ["护士"])]) "HSA.E7" "疯狂之夜" "医院"
    action q "9" "医生" "主死" "医院" [] (deaths := ["主人公"])
  for m in ["BTX","BTX+","WM"] do
    action (on (state seed m "时间旅者") [("医生","友",2)]) "9" "医生" "失败" "医院" [] (failure := true)
  action (on (state seed "WM" "祭品") [("医生","密",2),("医生","不安",2)]) "9" "医生" "全死" "医院" []
    (deaths := ["主人公","医生","护士","男学生"])
  for k in ["HSA.R3","AHR.R12","LL.R2","LL.R4"] do
    let q := ruleUse (state seed ((k.splitOn ".").headD "") "监视者" 3) k
    let q := put (on q [("神社","密",2)]) [("noHost",.b true)]
    action q "9" k "主死" "" [] (deaths := ["主人公"])
  let q := put (state seed "HSA" "丧尸") [("dead",cards ["医生"])]
  action q "9" "丧尸" "尸移" "医院" ["医生","神社"] (movements := [("医生","神社")])
  action (on q [("医院","密",1)]) "9" "丧尸" "尸移" "医院" ["医院#1","都市"] [("都市","密",1)] [("医院","密",1)]
  IO.println "第九阶段任意项的杀害、主死、失败、全死及两种尸体位移通过"
def selectX (q : Machine.State) (ks : List String) := put q [("x",seq Casting.ruleT (ks.map (V.key "规则")))]
def current (q : Machine.State) := val q (Deal.current (Casting.card "医生"))
def begin (s : Machine.State) := {put s [("phase",t "1"),("loop",.n 2),("hasPrev",.b true)] with pc:=pc "轮初强制"}
def firstDay (seed : Machine.State) : IO Unit := do
  for m in ["BTX","BTX+"] do
    let q := state seed m "平民"
    let q := selectX (begin q) [m++".R6"]
    for n in [0,1] do
      let p := put q [("prevLoc",← see q "loc"),("prevTokens",marked [("医生","希",n)])]
      check (← step (← step p)) "tokens" (marked (if n == 0 then [] else [("医生","不安",2)]))
  for n in [2,3] do
    let s := selectX (begin (state seed "MC" "平民")) ["MC.R12"]
    let q ← step (← step (put s [("prevMeter",.just (.n n))]))
    check q "meter" (.just (.n (if n == 2 then 1 else 0)))
    check q "raises" (.b (n == 2))
  let q := selectX (begin (state seed "MZ" "忍者")) ["MZ.R11"]
  let q := put q [("prevDead",cards ["医生"])]
  let opts ← IO.ofExcept (Machine.enabled Round.program q)
  let actions := ["MZ.R1","MZ.R11"].map fun k => choice ["J"] "轮初强制" [k,"医生"]
  ok (opts == actions) "因果之绊及诸神之骰有双重发动或漏项"
  for a in actions do
    let u ← step (← step q a)
    check u "attached" (seq Deal.placeT [site "医生"])
    expect "附EX" (← current u) (r "关键人物")
    expect "取下" (← current (put u [("attached",seq Deal.placeT [site "库存"])])) (r "忍者")
  for (m,key) in [("BTX+","BTX+.R13"),("AHR","AHR.R11"),("LL","LL.R12")] do
    let q := selectX (begin (state seed m "平民")) [key]
    for loops in [2,3] do
      let q := put q [("loops",.n loops)]
      expect key (← ev q "G6.授予") (.pair (.b (loops == 2)) (.b true))
    let k := state seed m "因果残片"
    let q := put (begin k) [("prevLoc",← see k "loc"),("prevTokens",marked [("医生","友",2)])]
    expect m (← ev q "G6.授予") (.pair (.b true) (.b false))
    expect m (← ev (put q [("prevDead",cards ["医生"])]) "G6.授予") (.pair (.b false) (.b true))
  let q := begin (state seed "AHR" "叙述者")
  expect "叙述者" (← ev (put q [("prevMeter",.just (.n 3))]) "G6.授予") (.pair (.b true) (.b false))
  IO.println "开轮因果线、MC 升槽、MZ 附身共享项、超越世界线及因果残片通过"

def dealCases (seed : Machine.State) : IO Unit := do
  for (m,u) in [("MZ","预言家"),("HSA","狼人")] do
    let q := state seed m u
    for p in ["J","0"] do
      let menu ← array (← val q (.call "G6.落点" (.lit (seat p))))
      ok (menu.contains (site "医生") == (p != "J")) (u++"限制J")
  for m in ["BTX","BTX+"] do
    for n in [2,3] do
      let q := selectX (on (state seed m "平民") [("医生","不安",n)]) [m++".R8"]
      expect m (← current q) (r (if n == 3 then "杀人狂" else "平民"))
      expect m (← current (put q [("dead",cards ["医生"])])) (r "平民")
  for u in ["平民","因果残片"] do
    for n in [0,1] do
      let q := selectX (on (state seed "AHR" u n) [("医生","密",1),("医生","友",1)]) ["AHR.R10"]
      expect u (← current q) (r (if n == 1 then "杀人狂" else u))
  for u in ["平民","胆小鬼","纸老虎"] do
    let q := state seed "HSA" u
    expect u (← current q) (r u)
    expect u (← current (put q [("dead",cards ["医生"])])) (r "丧尸")
  for m in ["BTX","BTX+","WM","AHR"] do
    let q := state seed m (if m == "AHR" then "次元旅者" else "时间旅者")
    let q := put q [("zones",seq Deal.entryT [shown "J" "禁止友好" "医生",shown "0" "友好+1" "医生"])]
    expect m (← val q (.call "G6.增加" (.lit (seq Deal.placeT [])))) (marked [("医生","友",1)])
  let q := put (state seed "MZ" "平民") [("zones",seq Deal.entryT
    [shown "J" "禁止友好" "医生",shown "0" "横向移动" "医生"])]
  expect "无心无灵犀" (← ev q "G6.移动") (loc [("医生","神社")])
  expect "心无灵犀" (← ev (selectX q ["MZ.R7"]) "G6.移动") (loc [])
  for n in [1,2] do
    let x := on (state seed "HSA" "纸老虎") [("医生","不安",n)]
    expect "纸老虎不死" (← val x (Death.immortal (Casting.card "医生"))) (.b (n == 1))
    expect "纸老虎无视" (← val x (Friendly.immunity (Casting.card "医生")).second.first) (.b (n == 2))
  for m in ["WM","MZ"] do
    let q := state seed m "永生者"
    expect "永生者" (← val q (Death.immortal (Casting.card "医生"))) (.b true)
  let q := selectX (on (state seed "AHR" "平民") [("医生","绝",1)]) ["AHR.R6"]
  expect "傀儡" (← val q (Friendly.immunity (Casting.card "医生"))) (.pair (.b true) (.pair (.b false) (.b true)))
  IO.println "临时身份、无视、不死、落点与禁止优先通过"
def faced (seed : Machine.State) (m u v : String) (n := 0) :=
  let q := board seed "七事件" m (m++".R2") [("医生",u,"医院"),("护士",v,"医院")]
  put q [("meter",.just (.n n))]
def passageTest (seed : Machine.State) : IO Unit := do
  for (m,u,v,slot,event,title,marks,expected) in [
      ("MZ","平民","预言家",0,"MZ.E8","自杀",[("医生","不安",3)],false),
      ("MZ","强迫症","预言家",0,"MZ.E8","自杀",[],false),
      ("MZ","强迫症","平民",0,"MZ.E8","自杀",[],true),
      ("MC","强迫症","平民",1,"MC.E9","自杀",[],true),
      ("MC","平民","侦探",0,"MC.E9","自杀",[],true),
      ("MC","平民","侦探",1,"MC.E9","自杀",[],false),
      ("MC","平民","平民",1,"MC.E9","自杀",[("医生","密",2)],true),
      ("MC","平民","平民",1,"MC.E10","连续杀人",[("医生","密",2)],true),
      ("MC","平民","平民",1,"MC.E1","不安扩散",[("医生","密",2)],false),
      ("AHR","平民","平民",0,"AHR.E2","医院事故",[("医生","友",2)],false),
      ("AHR","平民","平民",1,"AHR.E2","医院事故",[("医生","友",2)],true),
      ("AHR","强迫症","平民",0,"AHR.E2","医院事故",[],true),
      ("AHR","平民","平民",0,"AHR.E6","次元转换",[],true),
      ("WM","祭品","平民",1,"WM.E1","不安扩散",[("医生","密",2)],true),
      ("LL","平民","监视者",0,"LL.E3","医院事故",[("医生","绝",1)],true),
      ("LL","平民","监视者",0,"LL.E3","医院事故",[("医生","不安",1)],false)] do
    let q := scheduled (on (faced seed m u v slot) marks) event title "医生"
    let s := if m == "MC" then ruleUse q "MC.R3" else q
    expect (event++u++v) (← val s (.call "G8.通过" (.lit ((c "医生").pair (z "医院"))))) (.b expected)
  let q := scheduled (on (faced seed "MZ" "平民" "预言家") [("医生","不安",1)]) "MZ.E8" "自杀" "医生"
  let q := put q [("loc",loc [("医生","医院"),("护士","学校")])]
  for owned in [false,true] do
    let steps ← step (if owned then selectX q ["MZ.R9"] else q)
    check steps "occurred" (seq .nat (if owned then [.n 1] else []))
  let twin := scheduled (on (faced seed "MC" "双胞胎" "平民") [("医生","不安",2)]) "MC.E4" "医院事故" "医生"
  check (← step twin) "virtual" (loc [("医生","学校")])
  IO.println "禁止先于强制、判密、里世界、侦探、双胞胎、监视及预言家门槛通过"

def killOne (seed : Machine.State) (m u v : String) (n := 0) : Machine.State :=
  put {(faced seed m u v n) with pc:=pc "任意提交"}
    [("deathRequests",die ["医生"]),("phase",t "9")]
def triggers (seed : Machine.State) : IO Unit := do
  for (u,v,n) in [("求爱者","心上人",6),("心上人","求爱者",6),("网络名流","平民",1)] do
    let m := if n == 1 then "LL" else "BTX"
    let s ← step (killOne seed m u v)
    expect u (← ev s "G4.死时增") (marked [("护士","不安",n)])
  for m in ["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"] do
    let s ← step (← step (killOne seed m "关键人物" "平民"))
    check s "demands" (texts ["失败"])
  for n in [1,2] do
    let s ← step (on (killOne seed "BTX" "不安定因子" "平民") [("都市","密",n)])
    expect "不安定因子" (← ev s "G4.死时要求") (texts (if n == 2 then ["失败"] else []))
    let s ← step (selectX (killOne seed "WM" "偏执狂" "平民") (if n == 2 then ["WM.R10"] else []))
    expect "偏执狂" (← ev s "G4.死时要求") (texts (if n == 2 then ["失败"] else []))
  let s ← step (on (killOne seed "MZ" "魔术师" "平民") [("医生","不安",2),("医生","绝",1)])
  expect "魔术师" (← ev s "MZ.I13/死时") (marked [("医生","不安",2)])
  for (u,n,trigger) in [("无面者",1,false),("无面者",2,false),("深潜者",3,true)] do
    let s ← step (killOne seed "WM" u "平民" n)
    check s "dead" (cards (if trigger then ["医生"] else []))
    expect u (← ev s "WM.I9/槽") (.just (.n (if trigger then n+1 else n)))
    expect u (← ev s "G4.死时揭示表") (seq (.pair Casting.cardT Casting.roleT)
      (if trigger then [(c "医生").pair (r u)] else []))
  let s ← step (killOne seed "AHR" "布道者" "平民")
  let q ← step (← step s (choice ["J"] "死亡后续" ["J","护士",";"]))
  check q "tokens" (marked [("护士","绝",1)])
  let r' ← step q
  for (name,w) in [("移动",true),("放弃",false)] do
    check (← step r' (choice ["J"] name [])) "world" (.b w)
  for loop in [1,2,3] do
    for day in [1,2] do
      let s ← step (put (killOne seed "LL" "密钥" "平民") [("days",.n 2),("day",.n day),("loop",.n loop)])
      let q ← step s
      check q "revealed" (seq (.pair Casting.cardT Casting.roleT) [(c "医生").pair (r "密钥")])
      check q "keyDays" (seq .nat (if loop <= 2 && day == 1 then [.n 2] else []))
      check q "keyDusk" (seq .nat (if loop <= 2 then [.n 2] else []))
      let close := put q [("day",.n 2)]
      let deaths ← array (← val close (.call "G9.日末主死" (.b true)))
      ok (deaths.length == if loop <= 2 then 1 else 0) "密钥当日、次日或轮限"
  IO.println "死时身份与揭示、轮限、世界移动、密钥时限通过"
def force (seed : Machine.State) : IO Unit := do
  let q := faced seed "MC" "心理医生" "平民" 1
  let x ← step {q with pc:=pc "五强制"} (choice ["J"] "强制" ["J","护士",";"])
  check x "removes" (marked [("护士","不安",1)])
  let q := on (faced seed "HSA" "胆小鬼" "平民") [("医生","不安",2)]
  let x ← step {q with pc:=pc "五强制"} (choice ["J"] "强制" ["J","医院","神社",";"])
  check x "moves" (loc [("医生","神社")])
  let q := put (faced seed "HSA" "鬼魂" "平民") [("dead",cards ["医生"]),("loc",loc [("医生","学校"),("护士","医院")])]
  let x ← step {q with pc:=pc "五强制"} (choice ["J"] "强制" ["J","护士",";"])
  check x "adds" (marked [("护士","不安",1)])
  for m in ["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"] do
    let q := faced seed m "杀人狂" "平民"
    let x ← step (← step {q with pc:=pc "九参数"})
    check x "dead" (cards ["护士"])
  let q := put (faced seed "LL" "怪杰" "平民") [("day",.n 3)]
  check (← step (← step {q with pc:=pc "九参数"})) "dead" (cards ["护士"])
  for (m,u,n) in [("MC","投毒者",2),("MC","投毒者",4),("AHR","魔笛手",2)] do
    let q := faced seed m u "平民" n
    let q ← step {q with pc:=pc "九参数"} (choice ["J"] "强制" ["J","护士",";"])
    let x ← step q
    check x "dead" (cards ["护士"])
    check x "demands" (texts (if n == 4 then ["主人公死亡"] else []))
  let q := on (faced seed "WM" "目击者" "平民" 1) [("医生","不安",4)]
  let x ← step (← step {q with pc:=pc "九参数"})
  check x "dead" (cards ["医生"])
  check x "meter" (.just (.n 2))
  let q := on (ruleUse (faced seed "HSA" "丧尸" "平民") "HSA.R1") [("医院","密",1)]
  let x ← step (← step {q with pc:=pc "九参数"} (choice ["J"] "强制" ["J","护士",";"]))
  check x "dead" (cards ["护士"])
  IO.println "五、九阶段强制处理通过"

def locks (seed : Machine.State) : IO Unit := do
  let contacts := ["巫女","妹妹","刑警","职员","男学生"]
  for n in [4,5] do
    let row := (contacts.map (·,"平民","学校")) ++ [("医生","关键人物","医院")]
    let q := board seed "交替" "LL" "LL.R5" row
    let q := put (selectX q ["LL.R10"]) [("letters",texts ["B","C","A"]),("死亡",cards (contacts.take n))]
    for suppressed in [false,true] do
      let s := if suppressed then put (on q [("医生","希",1)]) [("dead",cards ["医生"])] else q
      let w := if !suppressed && n == 5 then [seat "2"] else []
      check (← step s) "winners" (seq Deal.seatT w)
  for n in [1,2] do
    let q := selectX (state seed "WM" "平民" n) ["WM.R11"]
    let q := put {q with pc:=pc "复原"} [("extra.y2",.just (.key "规则" "WM.R4"))]
    let x ← step q
    check x "roundRule" (if n == 2 then .just (.key "规则" "WM.R4") else .null Casting.ruleT)
  let s := put (state seed "LL" "网络名流") [("loc",loc [("医生","医院"),("护士","神社"),("男学生","医院")]),
    ("activeUse",useOf "医生" 1 "医院" "" [])]
  let x ← step {s with pc:=pc "友好完成"}
  check x "adds" (marked [("护士","友",1),("护士","不安",1),("男学生","友",1),("男学生","不安",1)])
  let y ← step {x with pc:=pc "友好完成"}
  check y "adds" (marked [])
  IO.println "LL.A 锁胜与尸体压制、网络名流轮限、疯狂的真相通过"
def unusual (seed : Machine.State) : IO Unit := do
  let testHit := fun (a m e name : String) n (u : Bool) k => do
    let q := board seed "七事件" m (m++".R2") [(a,"平民","医院")]
    let q := scheduled (on (put q [("extra.limit",.just (.n 3)),("meter",.just (.n 0))]) [(a,k,n)]) (m++".E"++e) name a
    let hit ← val q (.call "G8.通过" (.lit ((c a).pair (z "医院"))))
    expect (a++name) hit (.b u)
  for n in [0,1,2,3,4,5] do
    testHit "教主" "MC" "8" "猎奇杀人" n (n >= 5) "不安"
    testHit "教主" "MC" "3" "前兆" n (n >= 1) "不安"
    testHit "仙人" "MC" "4" "医院事故" n (n >= 3) "不安"
    testHit "医生" "WM" "5" "廷达罗斯之嗅" n (n >= 2) "密"
    testHit "医生" "WM" "5" "廷达罗斯之嗅" n false "不安"
  let q := faced seed "AHR" "平民" "平民"
  let q := scheduled (put q [("eventBan",cards ["医生"])]) "AHR.E6" "次元转换" "医生"
  check (← step q) "occurred" (seq .nat [])
  let q := board seed "七事件" "MC" "MC.R1" [("黑猫","平民","神社")]
  let s := scheduled (put q [("meter",.just (.n 0))]) "MC.E9" "自杀" "黑猫"
  let q ← advance s "七步尾"
  check q "meter" (.just (.n 1))
  check q "occurred" (seq .nat [.n 1])
  check q "dead" (cards [])
  let q := board seed "七事件" "MC" "MC.R1" [("医生","平民","医院"),("大人物","侦探","都市")]
  let q := scheduled (put q [("meter",.just (.n 0)),("territory",.just (z "医院"))]) "MC.E4" "医院事故" "医生"
  for (a,h) in [("医院",true),("都市",false)] do
    let x ← step q ⟨.pick ["J"],[z a]⟩
    check x "occurred" (seq .nat (if h then [.n 1] else []))
  let q := board seed "七事件" "MC" "MC.R1" [("AI","平民","都市")]
  for n in [0,1,2,3,4,5,6] do
    let q := scheduled (on q [("AI","护",n)]) "MC.E4" "医院事故" "AI"
    let hit ← val q (.call "G8.通过" (.lit ((c "AI").pair (z "都市"))))
    expect "AI 实物" hit (.b (n >= 4))
  IO.println "教主、仙人、黑猫、手下、大人物、AI 及专用判定量通过"

def follow (seed : Machine.State) : IO Unit := do
  let q := faced seed "HSA" "平民" "平民"
  let x := put {q with pc:=pc "九强制"} [("attached",seq Deal.placeT [site "医院",site "神社",site "医院",site "医生"])]
  let q ← step x (choice ["J"] "地缚" ["J","护士",";","J","护士",";"])
  let q ← advance q "九参数"
  check q "attached" (seq Deal.placeT [site "护士",site "神社",site "护士",site "医院"])
  check q "dead" (cards ["医生"])
  check q "noHost" (.b true)
  let q := put (begin (state seed "MZ" "亲友")) [("oldFriends",cards ["医生"]),("prevDead",cards ["医生"])]
  let q ← step (← step q (choice ["J"] "轮初强制" ["MZ.R1","医生"]))
  check q "tokens" (marked [("医生","友",1)])
  expect "附身不改同批亲友" (← current q) (r "关键人物")
  let q := put (state seed "AHR" "爱丽丝" 0) [("activeUse",useOf "医生" 1 "医院" "" [])]
  check (← step {q with pc:=pc "友好完成"}) "adds" (marked [])
  let q := put (faced seed "LL" "网络名流" "网络名流")
    [("activeUse",useOf "医生" 1 "医院" "" [])]
  let q ← step {q with pc:=pc "友好完成"}
  check q "adds" (marked [("护士","友",1),("护士","不安",1)])
  let q ← step (put {q with pc:=pc "友好完成"} [("activeUse",useOf "护士" 1 "医院" "" [])])
  check q "adds" (marked [("医生","友",1),("医生","不安",1)])
  IO.println "HSA 冻结宿主与多人地缚、MZ 亲友同批、爱丽丝零槽及两张网络名流通过"
def wmBoundary (seed : Machine.State) : IO Unit := do
  for n in [0,1,2] do
    let q := selectX (faced seed "WM" "平民" "平民" n) ["WM.R9","WM.R11"]
    let start := {q with pc:=pc "日初"}
    let s ← IO.ofExcept (Machine.enabled Round.program start)
    if n == 0 then ok (s == [auto]) "零槽无感应" else
      let p ← step start (choice ["0"] "感应" ["医生"])
      check p "adds" (marked [("医生","友",2)])
      check (← step start (choice ["0"] "放弃" [])) "tokens" (marked [])
    let reward := {q with pc:=pc "奖励"}
    let options ← IO.ofExcept (Machine.enabled Round.program reward)
    if n < 2 then ok (options == [auto]) "低槽无奖励" else
      for x in ["获得","放弃"] do
        let r ← step reward (choice ["0","1","2"] x [])
        let some row := r.log.getLast? | throw (IO.userError "轮末奖励")
        for p in ["J","0","1","2"] do
          let tag := (Machine.project p row.messages).filter (·.1 == "X")
          ok (tag == if p != "J" && x == "获得" then [("X",["流言四起"])] else []) "轮末X"
  IO.println "WM 0、1、2 槽日初及轮末，选择和逐席投影通过"

def afterMove (seed : Machine.State) : IO Unit := do
  let q := put (faced seed "AHR" "平民" "平民" 1) [("world",.b true),("days",.n 2)]
  let q ← step {q with pc:=pc "换日"}
  check q "world" (.b false)
  let q ← advance {q with pc:=pc "九强制"} "九参数"
  check q "meter" (.just (.n 1))
  let both := seq Casting.ordT [(c "医生").pair ((r "主谋").pair (.just (r "传谣人")))]
  for (n,u) in [(0,"主谋"),(1,"传谣人"),(2,"主谋")] do
    expect u (← current (put q [("roleMap",both),("meter",.just (.n n))])) (r u)
  IO.println "日末新移动不结转，双面轮换通过"

def lockPriority (seed : Machine.State) : IO Unit := do
  let dead := ["巫女","妹妹","刑警","职员"]
  let q := put (selectX (killOne seed "LL" "关键人物" "平民") ["LL.R10"])
    [("letters",texts ["B","C","A"]),("死亡",cards dead)]
  let q ← advance q "任意步尾"
  let marks := fun s => do
    let actual ← array (← see s "死亡")
    ok (actual.length == 5 && (dead++["医生"]).all fun a => actual.contains (c a)) "死亡标志并集"
  marks q
  check q "demands" (texts ["失败"])
  let r ← step q
  ok (r.pc == .finish "2" []) "A 与关键人物失败同点"
  let q := put (killOne seed "LL" "平民" "平民") [("死亡",cards (dead++["医生"]))]
  marks (← step q)
  IO.println "LL.A 同点优先，复死不重计通过"

def eventEnd (seed : Machine.State) : IO Unit := do
  let s := board seed "七事件" "MC" "MC.R2" [("医生","平民","医院"),("AI","平民","都市")]
  let s := put (on s [("医生","不安",2)]) [("meter",.just (.n 0)),("days",.n 4)]
  let q ← step (put s [("calendar",seq Casting.dayT [])])
  ok (q.pc == pc "事件尾") "空日历不进七段"
  let q ← advance (scheduled s "MC.E6" "封锁" "医生") "七步尾"
  check q "blocked" (seq Casting.areaT [z "医院"])
  check q "blockExpiry" (seq (.pair .nat Casting.areaT) [(V.n 3).pair (z "医院")])
  ok (!q.log.any fun it => it.messages.any (·.kind == "无现象")) "封锁算现象"
  let mut p := q
  for day in [2,3,4] do
    p ← step {p with pc:=pc "换日"}
    check p "day" (.n day)
    check p "blocked" (seq Casting.areaT (if day == 4 then [] else [z "医院"]))
  let ai := put {s with pc:=pc "七调用"} [("callTitle",t "封锁")]
  let ai ← advance ai "友好续成"
  check ai "blocked" (seq Casting.areaT [])
  check ai "blockExpiry" (seq (.pair .nat Casting.areaT) [])
  check ai "meter" (.just (.n 0))
  let empty ← advance (scheduled s "MC.E4" "医院事故" "医生") "七步尾"
  check empty "meter" (.just (.n 1))
  ok (empty.log.any fun it => it.messages.any (·.kind == "无现象")) "登记与槽增加不计现象"
  IO.println "空日历、真实封锁的起止、调用无效及无现象通过"
def singular (seed : Machine.State) : IO Unit := do
  for (meter,called,prior,plot) in [
      (0,false,false,0),(0,false,true,0),(0,true,false,0),
      (1,false,false,0),(1,false,false,1),(1,true,false,1)] do
    let s := board seed "七事件" "AHR" "AHR.R2"
      [("医生","平民","医院"),("AI","主谋","都市")]
    let z' := if called then "都市" else "医院"
    let s := scheduled (put s [("loop",.n 2),("days",.n 2),("meter",.just (.n meter)),
      ("occurred",seq .nat (if prior then [.n 1] else [.n 2])),
      ("tokens",marked [("医生","友",2),("医生","不安",2),(z',"密",plot)])]) "AHR.E3" "奇点" "医生"
    let s := if called then put {s with pc := pc "七调用"} [("callTitle",t "奇点")] else s
    let q ← step (← step (← step s))
    let first := !called && !prior && meter == 0
    let death := first || (meter == 1 && plot == 1)
    check q "meter" (.just (.n meter))
    check q "world" (.b (!first))
    check q "demands" (texts (if death then ["主人公死亡"] else []))
    check q "occurred" (seq .nat ((if prior then [V.n 1] else [V.n 2]) ++ (if called then [] else [.n 1])))
  IO.println "奇点表与里，首发、跨轮同日与 AI 调用通过"
def butterfly (seed : Machine.State) : IO Unit := do
  for (m,k) in [("BTX","BTX.E6"),("BTX+","BTX+.E8")] do
    let q := board seed "七事件" m (m++".R3") [("医生","平民","医院"),("护士","时间旅者","医院"),("男学生","平民","学校")]
    let q := scheduled (on q [("医生","不安",2)]) k "蝴蝶效应" "医生"
    let q ← step q
    let opts ← IO.ofExcept (Machine.enabled Round.program q)
    ok (opts.length == 6) "蝴蝶应有两个目标和三种筹码"
    for a in ["医生","护士"] do
      for kind in ["友","不安","密"] do
        let pick := choice ["J"] "事件参数" ["J",a,kind,";"]
        ok (opts.contains pick) "蝴蝶参数"
        check (← step q pick) "adds" (marked [(a,kind,1)])
    let cat := board seed "七事件" m (m++".R3") [("黑猫","平民","神社")]
    let blank ← advance (scheduled cat k "蝴蝶效应" "黑猫") "七步尾"
    check blank "tokens" (marked [])
    expect "黑猫替换仍判真实发生" (← ev blank "G9.轮末依据") (texts [m++".R3"])
    let ai := board seed "七调用" m (m++".R3") [("AI","主谋","都市")]
    let ai := scheduled (put ai [("callTitle",t "蝴蝶效应")]) k "蝴蝶效应" "AI"
    let picked ← step (← step ai) (choice ["0"] "事件参数" ["0","AI","密",";"])
    let done ← advance picked "友好续成"
    check done "tokens" (marked [("AI","密",1)])
    expect "AI 调用不判真实发生" (← ev done "G9.轮末依据") (texts [])
  let q := faced seed "BTX" "平民" "时间旅者"
  let q := scheduled (on q [("医生","不安",2)]) "BTX.E7" "谋杀" "医生"
  let picked ← step (← step q) (choice ["J"] "事件参数" ["J","护士",";"])
  let p ← advance picked "七步尾"
  check p "dead" (cards [])
  check p "occurred" (seq .nat [.n 1])
  for who in ["J","0","1","2"] do
    ok (p.log.any fun row => (Machine.project who row.messages).contains ("无现象",["谋杀"])) "时间旅者无现象"
  IO.println "BTX、BTX+ 蝴蝶目标与三种筹码、黑猫与 AI 记录差异、时间旅者无现象通过"
def test (args : List String) : IO Unit := do
  let .ok (.arr rows) := Lean.Json.parse (← IO.FS.readFile "tests/configs.json")
    | throw (IO.userError "制作样例")
  let seed ← IO.ofExcept (Flow.beginGame Round.program Round.extra rows[0]!)
  if args.isEmpty || args.contains "公示" then publicDeaths seed
  if args.isEmpty || args.contains "场景" then
    opening seed
    events seed
    countTest seed
    curse seed
    moves seed
    lockAndJoint seed
    reselect seed
    negative seed
    route seed
  if args.isEmpty || args.contains "1" then
    endings seed
  if args.isEmpty || args.contains "2" then
    powers seed
    ninth seed
  if args.isEmpty || args.contains "3" then
    firstDay seed
    dealCases seed
  if args.isEmpty || args.contains "4" then
    passageTest seed
    triggers seed
  if args.isEmpty || args.contains "5" then
    force seed
    locks seed
  if args.isEmpty || args.contains "6" then
    unusual seed
    follow seed
  if args.isEmpty || args.contains "7" then
    wmBoundary seed
    afterMove seed
    lockPriority seed
    eventEnd seed
  if args.isEmpty || args.contains "8" then
    singular seed
  if args.isEmpty || args.contains "9" then
    butterfly seed
end ReviewScenarios
def main := ReviewScenarios.test
