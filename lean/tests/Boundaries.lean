import Model
import Adapter
open Lean Forward

def verifyAt (label : String) (cond : Bool) : IO Unit := do
  unless cond do throw (IO.userError label)

def reselect (cfg : Config) : IO Unit := do
  let c := {cfg with extra := {limit := some 3}, roster :=
    [⟨"仙人",some Config.common,some "远方",[]⟩,⟨"医生",some ⟨"传谣人",none⟩,some "医院",[]⟩,
     ⟨"护士",some ⟨"主谋",none⟩,some "医院",[]⟩]}
  for z in ["神社","医院"] do
    let b : Board := {loc := [("仙人",z),("医生","医院"),("护士","神社")],dead := ["医生","护士"]}
    let s : State := {config := c,now := {board := b,pc := .active,phase := "6",day := 1, stack := [job (.friend (.next (.revive "0" "医生"))),job .optional]}}
    let who := if z == "医院" then "医生" else "护士"
    let l := if z == "医院" then Label.auto else .pick ["0"] (.choice "复活" [who])
    verifyAt "补选控制权" ((enabled s).toOption == some [l])
    let .ok u := step s l | throw (IO.userError "补选")
    let .ok t := expand u [] | throw (IO.userError "自动复活")
    verifyAt "复活加友" (t.state.now.board.living who && t.state.now.board.count who "友" == 3)

def addition (c : Config) : IO Unit := do
  let loc := [("医生","医院"),("职员","医院")]
  let b : Board := {loc, tokens := [(("医院","密"),2)]}
  let c := {c with roster := loc.map fun (a,z) => ⟨a,some Config.common,some z,[]⟩}
  let .ok v := commit c b {} (hospital c b "医院事故") | throw (IO.userError "事故")
  verifyAt "两平民同批" (v.killed == ["医生","职员"] && v.demands == ["主人公死亡"])
  let b := {b with tokens := [(("医生","希"),1),(("医生","绝"),1)]}
  let .ok u := commit c b {} [sub "测试" "医生" "友"] | throw (IO.userError "减友")
  verifyAt "希望与绝望" (effective c u.board "医生" == ⟨1,1,0⟩ &&
    !ignoresFriend c b "医生" && differences c {board := b} {board := u.board} == [])
  let rules : List Clause := [⟨"k",0,["甲"],true,false⟩,⟨"k",1,["乙"],true,false⟩,⟨"w",1,["丙"],true,false⟩]
  verifyAt "独立命题" ((resolve rules "k").toOption == some (some ["甲"]) &&
    (resolve rules "w").toOption == some (some ["丙"]))

def agents (c : Config) : IO Unit := do
  let loc := c.roster.filterMap (fun a => a.origin.map (a.name,·))
  let b : Board := {loc}
  let s : State := {config := c,now := {board := b,pc := .active,phase := "7",day := 1,stack := [job (.incident (.effect ⟨"LL.E2","首次","实","临时工","临时工？","0","2",⟨.«代理死亡»,none⟩,[]⟩)),job .optional]}}
  let .ok ls := enabled s | throw (IO.userError "联合选择")
  verifyAt "完整积" (ls.length == b.live.length ^ 2)
  let l := Label.pick ["0","2"] (.choice "事件参数" ["0","女学生",";","2","男学生",";"])
  let .ok t := step s l | throw (IO.userError "代理分量")
  let ms := (t.log.getLast?.map Entry.messages).getD []
  verifyAt "代理私见" (project "0" ms == [("选择",["女学生"])] && project "2" ms == [("选择",["男学生"])] &&
    (project "J" ms).isEmpty && (project "1" ms).isEmpty)
  let .ok u := step t .auto | throw (IO.userError "联合提交")
  verifyAt "不死" (u.now.board.dead == ["男学生"])

def worldCompletion (c : Config) : IO Unit := do
  for r in ["爱丽丝","提线木偶","童谣"] do
    let b : Board := {loc := [("刑警","都市"),("职员","都市")],roles := [("刑警",⟨r,none⟩)],meter := some 1,tokens := [(("刑警","友"),5),(("刑警","密"),1)]}
    let s : State := {config := c,now := {pc := .active,phase := "6",board := b,stack := [job (.post (.use ⟨"0","刑警","2","都市","",["职员"]⟩)),job .optional]}}
    let .ok t := expand s [] | throw (IO.userError ("完成后 " ++ r))
    let q := t.state.now
    verifyAt ("世界移动 " ++ r) (q.board.meter == some 1 && (q.past "世界移动" "日").length == 1)
    verifyAt ("身份后续 " ++ r) (if r == "爱丽丝" then q.board.count "职员" "希" == 1 else
      q.board.dead == [if r == "提线木偶" then "刑警" else "职员"])

def emergency (config : Config) : IO Unit := do
  let loc := [("医生","医院"),("护士","医院"),("职员","都市"),("AI","都市")]
  let board : Board := {loc,tokens := [(("医院","密"),2),(("医生","不安"),2)]}
  let c := {config with calendar := [⟨1,"医院事故","","FS.E2","医生",""⟩],roster := loc.map fun (a,z) => ⟨a,some Config.common,some z,[]⟩}
  for invoked in [false,true] do
    let work := if invoked then callIncident c "医院事故" else [job (.incident .event)]
    let state : State := {config := c,now := {phase := "7",day := 1,pc := .active,board,stack := work ++ [job .optional]}}
    let .ok t := expand state [] | throw (IO.userError "医院事故自动段")
    let batch := t.state.log.find? fun e => e.after.board.dead == ["医生","护士"]
    verifyAt "同批与主死" (batch.any fun e => e.after.demands.contains "主人公死亡")
    verifyAt "调用次数" ((t.state.now.past "发生" "局").length == if invoked then 0 else 1)
    if invoked then
      verifyAt "调用无公告或完成" ((t.state.now.past "事件完成").isEmpty &&
        !t.state.log.any (·.messages.any (·.kind == "事件")))
    else verifyAt "要求跳轮末" (t.state.log.any (·.after.phase == "轮末"))

def sixth (config : Config) : IO Unit := do
  let c := {config with x := ["LL.R8","LL.R11"]}
  let p : Core := {phase := "5",pc := .active,letters := some .ABC,day := 1,stack := [job .optional]}
  let s : State := {config := c,now := p.record (c.names.map fun a => Job.mk "沟通" [a])}
  let .ok t := step s (.pick ["J"] (.choice "结束" [])) | throw (IO.userError "LL 阶段转移")
  let .ok u := expand t [] | throw (IO.userError "LL 兑现")
  verifyAt "LL 个人胜利" (t.now.phase == "6" && t.now.lock == some ["1"] &&
    outcome u.state.now == some ["1"] && (enabled u.state).toOption == some [])

def largeJoint (c : Config) : IO Unit := do
  let actors := ["临时工","临时工？"]
  let cards := actors ++ ((Tables.characters.map Character.name).filter (!actors.contains ·)).take 24
  let board : Board := {loc := cards.map (·,"都市")}
  let j := incidentJob "HSA.E4" "首次" actors (.«孤守»,[])
  let s : State := {config := c,now := {board,pc := .active,phase := "7",day := 3,stack := [job (.incident (.effect j))]}}
  let .ok (.power _ "孤守" alphabet n _ _) := instruction s | throw (IO.userError "孤守域")
  verifyAt "孤守按目标分页" (n == 26 && alphabet.length == 3)
  let .ok [first] := successors s 0 1 | throw (IO.userError "首项")
  let .ok [last] := successors s (3^n-1) 2 | throw (IO.userError "末项")
  for t in [first,last] do
    let [.submit f] := t.now.stack | throw (IO.userError "缺冻结批")
    verifyAt "共同目的地保留两来源" (f.moves.length == 50 && compatible f.moves)
  verifyAt "首末不同" (first.now.stack != last.now.stack)

def main : IO Unit := do
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "JSON")
  for row in rows do
    let .ok c := Wire.decode row | throw (IO.userError "配置")
    for i in allSeats do
      let v := firstView c i
      verifyAt "初见" (v.secret == (if i == "J" then some c else none) && v.d == c.d)
      if ["BTX","BTX+"].contains c.m then
        verifyAt "候选" ((c.rules.filter (!·.y)).length == (if c.m == "BTX" then 7 else 8) &&
          v.incidents.length == (if c.m == "BTX" then 9 else 11) && c.x.length == 2)
    verifyAt "范围外" ([ {c with special := "单本"}, {c with m := "MZ+"} ].all fun v => match validate v with | .error .outside => true | _ => false)
    if c.m == "LL" then
      agents c
      sixth c
    if c.m == "AHR" then worldCompletion c
    if c.m == "HSA" then largeJoint c
    if c.m == "FS" then
      verifyAt "双 X 冲突" (match validate {c with x := ["FS.R5","FS.R6"]} with
        | .error (.conflict _) => true | _ => false)
      reselect c
      addition c
      emergency c
    if c.m == "MZ" then
      verifyAt "无派生授牌" (grants c {loop := c.loops} false == (false,false))
    if c.m == "WM" then
      for n in [0,1] do
        let p : Core := {loop := 1,board := {meter := some 4},demands := ["失败"]}
        let u := (branch {c with d := some n} p).1
        verifyAt "提前耗尽" (if n == 0 then outcome u == some ["J"] else u.pc == .prepare)
  IO.println "授权、补选、G1、G3、G6、G11 通过"
