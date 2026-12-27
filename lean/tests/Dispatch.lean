import Model
import Adapter
open Lean Forward

def checkCase (k : String) (v : Bool) : IO Unit := do
  unless v do throw (IO.userError k)

def localConfig (c : Config) (rs : List (String × String × String)) :=
  {c with roster := rs.map (fun (a,r,z) => ⟨a,some ⟨r,none⟩,some z,[]⟩),extra := {}}

def stateAt (c : Config) (b : Board) (stage : String) (fs : List Frame) : State :=
  {config := c,now := {phase := stage,board := b,pc := .active,day := 1,leader := some 0,stack := fs ++ [job .optional]}}

def drain (s : State) (key : String) : IO State := do
  let mut t := s
  for _ in [:100] do
    if [job .optional,job (.action .exitStep)].contains (t.now.stack.headD (job (.action .flip))) then return t
    let .ok [u] := successors t 0 1 | throw (IO.userError (key ++ " 缺少后继"))
    if u.log.getLast?.map Entry.label == some .auto then
      checkCase (key ++ " 自动秩 " ++ toString (autoRank t) ++ "→" ++ toString (autoRank u)) (autoRank u < autoRank t)
    t := u
  throw (IO.userError (key ++ " 未到检查点"))

def eventWitness (cfg : Config) (e : Incident) : IO Unit := do
  let c := localConfig cfg [("医生","平民","医院"),("护士","平民","医院"),("职员","平民","都市")]
  let loc := c.roster.filterMap fun a => a.origin.map (a.name,·)
  let meter := if ["AHR","WM","MC"].contains c.m then some 0 else none
  let b : Board := {loc,meter,tokens := [(("医生","不安"),6),(("医生","友"),6),(("医生","密"),3),(("医院","密"),3),(("都市","密"),1)]}
  let actor := if (crowd e.key).isSome then "医院" else "医生"
  let d : Day := ⟨1,e.name,"",e.key,actor,""⟩
  let s := stateAt {c with calendar := [d]} b "7" [job (.incident .event)]
  let .ok t := step s .auto | throw (IO.userError e.key)
  checkCase (e.key ++ " 发生") (t.now.occurred e.key)
  let u ← drain t e.key
  checkCase (e.key ++ " 提交") (!u.now.used.isEmpty && decide u.now.used.Nodup)
  checkCase (e.key ++ " 完成") ((u.now.past "事件完成").length == 1)
  if c.m == "MC" then
    checkCase e.key (u.now.board.meter == some (if e.key == "MC.E8" then 2 else if e.key == "MC.E11" then 0 else 1))
  if e.key == "MZ.E3" then checkCase e.key (u.now.demands.contains "主人公死亡")
  if ["MZ.E2","MC.E2"].contains e.key then
    checkCase e.key (u.now.board.ex == [(1,"医生")] && !(targets c u.now (.hero 0)).contains "医生")
  if e.key == "MC.E11" then checkCase e.key (u.now.tasks.any (·.payload.name == "立即结束"))
  if e.key == "MC.E6" then
    let blocked := announce "封锁" ["医院"]
    let quiet := announce "无现象" [e.name]
    checkCase "首次封锁" (u.now.limits.blocked.contains "医院" && u.log.any (·.messages.contains blocked) &&
      !u.log.any (·.messages.contains quiet))
    let repeated ← drain {s with now := {s.now with limits := {s.now.limits with blocked := ["医院"]}}} e.key
    checkCase "重复封锁只有公告" (repeated.log.any (·.messages.contains blocked) &&
      repeated.log.any (·.messages.contains quiet))
  IO.println (e.key ++ " " ++ toString u.log.length)

def mzCheck (cfg : Config) : IO Unit := do
  let base := localConfig cfg [("职员","亲友","都市"),("医生","强迫症","医院"),("护士","预言家","医院"),("转校生","忍者","学校")]
  let c := {base with y := "MZ.R1",x := ["MZ.R11","MZ.R9"]}
  let b : Board := {loc := [("职员","都市"),("医生","医院"),("护士","医院")]}
  let s := stateAt c b "轮初" [job (.action .openingForced)]
  let p := {s.now with prev := some {b with dead := ["转校生","职员"]},loop := 2}
  let s := {s with now := p.record [⟨"揭示",["职员","亲友"]⟩]}
  let .ok picks := enabled s | throw (IO.userError "MZ 轮初")
  checkCase "MZ 合并来源" (picks == ["MZ.R1","MZ.R11"].map fun r => Label.pick ["J"] (.choice "轮初强制" [r,"职员"]))
  let t ← drain s "MZ 同批"
  checkCase "MZ 冻结" (t.now.board.count "职员" "友" == 1 && currentRole c t.now.board "职员" == some "关键人物")
  checkCase "MZ 脱附" (currentRole c {t.now.board with ex := []} "职员" == some "亲友")
  checkCase "MZ 禁置" (!(targets c p .author).contains "护士")
  checkCase "MZ 禁止优先" (!hit c p "MZ.E8" "自杀" "医生" "" &&
    hit c {p with board := {b with dead := ["护士"]}} "MZ.E8" "自杀" "医生" "")
  let ninja := {b with roles := [("职员",⟨"忍者",none⟩)]}
  let choices := eventPart c {p with board := ninja} "MZ.E9" "真实" "职员" "实" "" .«自白»
  checkCase "MZ 忍者" (choices.any (·.args == ["主谋"]) && !choices.any (·.args == ["平民"]))
  let fake := {p with board := ninja}
  checkCase "MZ 末" (fails c (fake.record [⟨"揭示",["职员","主谋"]⟩]) "MZ.R3" && fails c p "MZ.R8")
  let wizard := {ninja with roles := [("职员",⟨"魔术师",none⟩)],tokens := [(("职员","不安"),3)]}
  let s := stateAt c wizard "7" []
  let u ← drain (appendEdge s .auto (s.now.batch 0 "杀" [kill "杀" "职员"],[])) "魔术师"
  checkCase "魔术师清零" (u.now.board.count "职员" "不安" == 0)

def mcCheck (cfg : Config) : IO Unit := do
  let c := localConfig cfg [("医生","侦探","医院"),("女学生","双胞胎","学校"),("职员","投毒者","都市")]
  let c := {c with x := ["MC.R12","MC.R10"]}
  let b : Board := {loc := [("医生","医院"),("女学生","学校"),("职员","都市")],meter := some 0,tokens := [(("医院","密"),1)]}
  let p : Core := {board := b,day := 1,phase := "7"}
  checkCase "双胞胎实位" (!hit c p "MC.E4" "医院事故" "女学生" "")
  let u ← drain (stateAt c b "7" [job (.incident (.effect (incidentJob "MC.E4" "首次" ["女学生"] (.«医院事故»,[]))))]) "双胞胎"
  checkCase "双胞胎死亡落点" (u.now.board.dead.contains "女学生" && u.now.board.position "女学生" == "学校")
  checkCase "MC 初轮" (bag (openingRequests c p) .meterUp == 0)
  for x in [2,3] do
    let q := {p with prev := some {b with meter := some x}}
    checkCase "MC 继轮" (bag (openingRequests c q) .meterUp == if x == 2 then 1 else 0)
  let poison := {b with meter := some 4}
  let s := stateAt c poison "9" [job (.phase .forced)]
  let t ← drain s "投毒者"
  checkCase "投毒者" (t.now.board.dead == ["职员"] && t.now.demands.contains "主人公死亡")
  let high := {p with board := {poison with tokens := [(("医生","不安"),12)]}}
  checkCase "MC 失败" (fails c high "MC.R1" && fails c p "MC.R2" && fails c p "MC.R5" && fails c high "MC.R10")
  for code in ["MC.E8","MC.E11"] do
    let cat := localConfig c [("黑猫","平民","神社")]
    let some e := cat.events.find? (·.key == code) | throw (IO.userError code)
    let d := Day.mk 1 e.name "" code "黑猫" ""
    let b : Board := {loc := [("黑猫","神社")],tokens := [(("黑猫","不安"),9)],meter := some 0}
    let t ← drain (stateAt {cat with calendar := [d]} b "7" [job (.incident .event)]) code
    checkCase "黑猫" (t.now.board.meter == some 1 && t.now.tasks.isEmpty && t.log.any (·.messages.contains (announce "无现象" [e.name])))

def hsaCheck (cfg : Config) : IO Unit := do
  let c := localConfig cfg [("医生","平民","医院"),("护士","纸老虎","医院"),("职员","鬼魂","都市"),("男学生","胆小鬼","学校")]
  let c := {c with y := "HSA.R1",x := ["HSA.R3","HSA.R9"]}
  let b : Board := {loc := [("医生","医院"),("护士","医院"),("职员","都市"),("男学生","都市")],dead := ["医生","职员"],tokens := [(("医院","密"),1),(("护士","不安"),1),(("护士","绝"),1),(("男学生","不安"),2)]}
  checkCase "密尸" ((corpses c b "医院").length == 2 && currentRole c b "医生" == some "丧尸" &&
    (zombieTargets c b).contains "护士")
  checkCase "纸老虎" (!(traits c b "护士").contains "不死" && (traits c b "护士").contains "必定无视友好")
  for a in ["医院#1","医生"] do
    let .ok v := commit c b {} (reviving c "仙人" a) | throw (IO.userError "复活")
    checkCase "虚实复活" ((corpses c v.board "医院").length == 1 &&
      v.board.living "医生" == (a == "医生") && v.board.count "医院" "密" == if a == "医生" then 1 else 0)
  let u ← drain (stateAt c b "5" [job (.phase .forced)]) "胆小鬼和鬼魂"
  checkCase "同批前盘" (u.now.board.count "男学生" "不安" == 3 && u.now.board.position "男学生" != "都市")
  let old := {b with ex := [(1,"神社")]}
  let u ← drain (stateAt c old "9" [job (.phase .dusk)]) "无人地缚"
  checkCase "地缚无目标" ((u.now.past "无目标" "日").length == 1 && u.now.board.ex == old.ex &&
    (ordinary c u.now "J").contains (.choice "能力" ["HSA.R3","主死",""]))
  let z := {b with ex := [(1,"护士")]}
  let u ← drain (stateAt c z "9" [job (.phase .dusk)]) "附身"
  checkCase "附着撤下时点" (u.now.board.dead.contains "护士" && u.now.board.ex == [(1,"医院")] &&
    (u.log.filter (·.messages.any (·.kind == "盘面"))).length == 2)

def advanceWM (s : State) (ls : List Label) : IO State := do
  match expand s ls with
  | .ok path => return path.state
  | .error (i,err) => throw (IO.userError s!"WM 第 {i} 步 {err}")

def wmDusk (cfg : Config) : IO Unit := do
  let c := localConfig {cfg with days := 1, loops := 2, d := some 1, y := "WM.R3", x := []}
    [("医生","杀人狂","医院"),("护士","深潜者","医院")]
  let b : Board := {loc := [("医生","医院"),("护士","医院")], meter := some 3}
  let endMenu := Label.pick ["J"] (.choice "结束" [])
  let decline := Label.pick heroes (.choice "放弃" [])
  let start := stateAt c b "8" [job (.phase .rotate)]
  let t ← advanceWM start []
  checkCase "深潜者死亡使 EX 3→4，阶段未结束" (t.now.board.meter == some 4 &&
    t.now.board.dead == ["护士"] && t.now.demands.isEmpty && t.now.stack == [job .optional])
  let u ← advanceWM t [endMenu]
  checkCase "日末才发狂，先处理轮末奖励" (u.now.phase == "轮末" &&
    u.now.demands.contains "主人公死亡" && (u.log.filter (·.messages.contains (announce "主人公死亡" []))).length == 1)
  let v ← advanceWM u [decline]
  checkCase "发狂后无下一轮" (v.now.pc == .answer)
  let guarded := {t with now := {t.now with limits := {t.now.limits with soldier := true}}}
  let win ← advanceWM guarded [endMenu,decline]
  checkCase "军人保护且无失败仍胜利" (outcome win.now == some heroes)
  let failed := {guarded with config := {c with y := "WM.R5"}}
  let lost ← advanceWM failed [endMenu,decline]
  checkCase "军人不挡独立失败，跳过余轮" (lost.now.pc == .answer && !lost.now.demands.contains "主人公死亡")
  let early := {t with now := {t.now with phase := "7", demands := ["主人公死亡"], stack := [job (.action .exitStep)]}}
  let skip ← advanceWM early [decline]
  checkCase "未到日末已死仍失去余轮" (skip.now.pc == .answer && skip.now.loop == 1)
  let low := {t with now := {t.now with board := {t.now.board with meter := some 3}}}
  let safe ← advanceWM low [endMenu,decline]
  checkCase "结算时降回 3 不发狂" (outcome safe.now == some heroes)

def wmCheck (cfg : Config) : IO Unit := do
  wmDusk cfg
  let c := localConfig cfg [("医生","深潜者","医院"),("护士","巫师","医院"),("职员","目击者","都市")]
  let b : Board := {loc := [("医生","医院"),("护士","医院"),("职员","都市")],meter := some 1,tokens := [(("职员","不安"),4)]}
  let s := stateAt c b "7" []
  let t ← drain (appendEdge s .auto (s.now.batch 0 "死亡" [kill "杀" "医生"],[])) "深潜者"
  checkCase "深潜者" (t.now.board.meter == some 2 && !((t.now.past "槽上升").isEmpty) &&
    t.log.any (·.messages.contains (announce "揭示" ["医生","深潜者"])))
  let u ← drain (stateAt c b "9" [job (.phase .forced)]) "目击者"
  checkCase "目击者" (u.now.board.dead == ["职员"] && u.now.board.meter == some 2)
  let q := {u.now with board := {u.now.board with meter := some 0}}
  checkCase "下降后历史" (fails c q "WM.R5" && fails c q "WM.R3" && fails c q "WM.R4")
  let w := loopEnd c {s.now with board := {b with dead := ["护士"]}}
  checkCase "巫师" (w.1.demands.contains "失败")
  let use := completedUse c s.now 0 "0" "护士" "1" "" ["医生"]
  checkCase "巫师选择" (use.1.stack.head? == some (job (.friend .wizard)) && use.2.contains (announce "揭示" ["护士","巫师"]))
  let c := {c with x := ["WM.R10","WM.R11"],extra := {y2 := some "WM.R3"}}
  for x in [1,2] do
    let r := (restore c {s.now with board := {b with meter := some x}}).1
    checkCase "替换 Y" (r.board.meter == some x && (r.past "替换Y").length == x-1)
    checkCase "偏执狂" ((skills c r "医生" "偏执狂").contains "关键人物")

def llCheck (cfg : Config) : IO Unit := do
  let c := localConfig cfg [("医生","关键人物","医院"),("护士","网络名流","医院"),("职员","监视者","都市")]
  let c := {c with y := "LL.R2",x := ["LL.R8","LL.R10"],days := 3}
  let b : Board := {loc := [("医生","医院"),("护士","医院"),("职员","都市")],tokens := [(("医生","希"),1),(("护士","绝"),3),(("医院","密"),1)]}
  let s := stateAt c b "7" []
  let p := {s.now with letters := some .ABC}
  checkCase "LL 密" ((effective c b "医院").p == 3 && b.count "医院" "密" == 1)
  checkCase "背叛" (p.traitors c == ["0","2"] && (p.traitors {c with y := "LL.R5"}).isEmpty)
  checkCase "怪杰" ((skills c {p with day := 3} "职员" "怪杰").contains "杀人狂" &&
    !(skills c p "职员" "怪杰").contains "杀人狂")
  let due := p.write c 0 ⟨"揭示",["护士","密钥"]⟩
  checkCase "密钥次日" (due.tasks.any (·.due == ⟨1,2,"日末"⟩) && (due.past "密钥").contains ["2"])
  let d := appendEdge s .auto (p.batch 0 "死亡" [kill "杀" "护士"],[])
  let t ← drain d "网络名流"
  checkCase "网络名流" (t.now.board.count "医生" "不安" == 1)
  let u := completedUse c p 0 "0" "护士" "1" "" ["医生"]
  checkCase "名流轮限" (u.1.times "0" "护士" "网络名流" "轮" == 1)
  let zero := {c with calendar := []}
  let .ok ⟨i,_⟩ := endingInstruction zero p .deduction | throw (IO.userError "C 空日历")
  checkCase "空积唯一" (i.labels == [.pick ["2"] (.choice "推理" [])])

def ahrCheck (c : Config) : IO Unit := do
  let base := localConfig c [("医生","平民","医院"),("护士","布道者","医院"),("职员","叙述者","都市")]
  let c := {base with x := ["AHR.R10","AHR.R12"]}
  let b : Board := {loc := [("医生","医院"),("护士","医院"),("职员","都市")],meter := some 3,tokens := [(("医生","友"),2),(("医生","不安"),1)]}
  let s := stateAt c b "7" []
  checkCase "派生杀人狂" (currentRole c b "医生" == some "杀人狂" && currentRole c {b with meter := some 2} "医生" == some "平民")
  checkCase "叙述者" (grants c {s.now with prev := some b} false == (true,true))
  checkCase "R12" ((ordinary c {s.now with phase := "9"} "J").contains (.choice "能力" ["AHR.R12","主死",""]))
  let t ← drain (appendEdge s .auto (s.now.batch 0 "死亡" [kill "杀" "护士"],[])) "布道者"
  checkCase "布道者" (t.now.board.count "医生" "绝" == 1)
  checkCase "末条件" (fails c {s.now with board := {b with meter := some 2}} "AHR.R4" && fails c t.now "AHR.R5")

-- 限于逐条核对受选域和本地槽，不将单条规则代入解释为完整制作。
def tableWitness (cfg : Config) : IO Unit := do
  for r in cfg.rules do
    let c := {cfg with y := if r.y then r.key else "",x := if r.y then [] else [r.key],extra := {b := some 2}}
    checkCase (r.key ++ " 槽来源") (c.contributions == r.slots.map (fun (a,n) => (a,r.key,n)))
    IO.println (r.key ++ " slots=" ++ toString c.slots.length)
  for i in cfg.roles do
    let c := localConfig {cfg with x := [],y := ""} [("医生",i.name,"医院")]
    let board := {clearBoard c with loc := [("医生","医院")]}
    let q : Core := {board,day := 1,phase := "5"}
    checkCase (i.key ++ " 当前身份") (currentRole c board "医生" == some i.name)
    checkCase (i.key ++ " 特性") (setEq (traits c board "医生") i.traits)
    checkCase (i.key ++ " 能力查询") ((skills c q "医生" i.name).contains i.name)
    let n := (ordinary c q "J").length + (ordinary c {q with phase := "9"} "J").length
    IO.println (i.key ++ " options=" ++ toString n)

def main : IO Unit := do
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "配置")
  for row in rows do
    let .ok c := Wire.decode row | throw (IO.userError "制作")
    tableWitness c
    for e in c.events do eventWitness c e
    if c.m == "MZ" then mzCheck c
    if c.m == "MC" then mcCheck c
    if c.m == "HSA" then hsaCheck c
    if c.m == "WM" then wmCheck c
    if c.m == "LL" then llCheck c
    if c.m == "AHR" then ahrCheck c
