import Model
import Adapter
open Lean Forward

def checkRule (key : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError key)

def eventRun (c : Config) (p : Core) (op : Program) : IO State := do
  let s : State := {config := c,now := {p with pc := .active,stack := [job op,job .optional]}}
  let .ok r := expand s [] | throw (IO.userError (reprStr op ++ " 自动段"))
  return r.state

def duel (c : Config) : IO Unit := do
  let q : Core := {loop := c.loops,day := 1,demands := ["失败"]}
  if c.m != "LL" then
    checkRule "G11 关闭" (outcome (branch {c with d := some 0} q).1 == some ["J"])
    checkRule "G11 开放" ((branch {c with d := some 1} q).1.pc == .prepare)
    checkRule "G11 胜利优先" (outcome (branch c {q with demands := []}).1 == some heroes)
  let empty := {c with roster := []}
  checkRule "G9 空键" (outcome (prepare empty {q with eligible := heroes}).1 == some heroes)
  let extra := [Casting.mk "转校生" (some Config.common) (some "学校") [],⟨"神灵",some Config.common,some "神社",[]⟩]
  let late := {c with roster := extra,extra := {day := some 2,loop := some 2}}
  let t := (prepare late q).1
  checkRule "K5 未登场" (t.board.live == ["转校生","神灵"] && (questionKeys late).length == 2)

def wm (c : Config) : IO Unit := do
  let d : Day := ⟨1,"灭绝之火","","WM.E7","医生",""⟩
  let c := {c with calendar := [d]}
  let b : Board := {meter := some 0,loc := [("医生","医院")],tokens := [(("医生","不安"),2)]}
  let p : Core := {board := b,day := 1,phase := "7",loop := 2}
  let before := {p with records := [(⟨1,1,"7"⟩,⟨"发生",["WM.E7","1","1","医生"]⟩)]}
  let a ← eventRun c p (.incident .event)
  let u ← eventRun c before (.incident .event)
  checkRule "WM 局次数" (a.log.any (·.after.board.dead == ["医生"]) && u.now.board.dead.isEmpty &&
      (u.now.past "发生" "局").length == 2 && u.log.any (·.messages.contains (announce "无现象" ["灭绝之火"])))
  for n in [3,4] do
    let q := {p with loop := 1,demands := ["失败"],board := {b with meter := some n}}
    checkRule "WM 余轮" ((branch c q).1.pc == if n == 4 then .prepare else .discuss)
    checkRule "WM 胜利" (outcome (branch c {q with demands := []}).1 == some heroes)
  checkRule "WM 无面者" ((skills c {p with board := {b with meter := some 2}} "医生" "无面者").contains "主谋")

def ahr (c : Config) : IO Unit := do
  let b : Board := {meter := some 0,loc := [("医生","医院"),("刑警","医院")]}
  let p : Core := {board := b,phase := "9",day := 1}
  for n in [:3] do
    let q := p.record (List.replicate n ⟨"世界移动",[]⟩)
    let s ← eventRun c q (.phase .dusk)
    checkRule "AHR 日槽" (s.now.board.meter == some (min n 1))
    checkRule "AHR 表里" (currentRole c s.now.board "医生" == some (if n == 0 then "强迫症" else "关键人物"))
  let q := {p with board := {b with tokens := [(("刑警","友"),5),(("刑警","护"),1)]}}
  let r := (completedUse c q 0 "0" "刑警" "2" "" ["刑警"]).1
  checkRule "提线木偶" (!(r.past "世界移动" "日").isEmpty && r.stack.any fun f => match f with
    | .submit x => x.requests == [kill "提线木偶" "刑警"]
    | _ => false)

def letters (c : Config) : IO Unit := do
  let p : Core := {phase := "6",letters := some .BCA,day := 1}
  let c := {c with x := ["LL.R8","LL.R11"]}
  let six := p.record (c.names.map fun a => Job.mk "沟通" [a])
  checkRule "LL B 锁胜" ((six.checkLock c).lock == some ["0"])
  let a := {six with phase := "9"}
  let c := {c with x := ["LL.R8","LL.R10"]}
  checkRule "LL A 去重" (((a.record (List.replicate 6 ⟨"死亡",["医生"]⟩)).checkLock c).lock.isNone)
  let five := a.record ((c.names.take 5).map fun x => Job.mk "死亡" [x])
  checkRule "LL A 锁胜" ((five.checkLock c).lock == some ["2"])
  let k : Core := {phase := "9",letters := some .ABC,day := c.days,pc := .active,stack := [job (.action .exitStep),job .optional],board := {loc := [("班长","学校")]}}
  -- 从生成冻结帧的边开始计数，提交和即时子批必须使用不同的日志位置。
  let state := appendEdge {config := c,now := k} .auto (k.batch 0 "阶段强制" [kill "日末" "班长"],[])
  let r ← match expand state [] with
    | .ok result => pure result
    | .error (i,reason) => throw (IO.userError s!"LL 最后日密钥第 {i} 步 {reason}")
  checkRule "LL 末日密钥" (r.state.log.any (·.after.demands.contains "主人公死亡"))
  let vals := [options "J" ["医生"] fun _ => {},options "1" ["职员"] fun _ => {}]
  let .ok ⟨ins,_⟩ := joint "同步" vals (fun _ => (a,[])) | throw (IO.userError "联合选择")
  let some l := ins.labels.head? | throw (IO.userError "无控制者")
  let some (_,ms) := ins.apply? l | throw (IO.userError "联合输入")
  checkRule "分量私密" (project "J" ms == [("选择",["医生"])] && project "1" ms == [("选择",["职员"])] &&
    (project "2" ms).isEmpty && (project "0" ms).isEmpty)

def extraCases (c : Config) : IO Unit := do
  if c.m == "HSA" then
    let b : Board := {loc := [("医生","医院")],dead := ["医生"],tokens := [(("医院","密"),1)]}
    let d : Day := ⟨1,"死者默示录","","HSA.E5","医院",""⟩
    let s ← eventRun {c with calendar := [d]} {board := b,day := 1,phase := "7"} (.incident .event)
    checkRule "HSA 群众" ((s.now.past "发生").length == 1 && s.now.board.loc == b.loc)
  if c.m == "MZ" then
    let b : Board := {loc := [("医生","医院")],tokens := [(("医生","不安"),2)]}
    let s ← eventRun c {board := b,day := 1,phase := "7"} (.incident .event)
    checkRule "MZ 真实登记" (s.now.occurred "MZ.E3" && s.now.board.dead.isEmpty &&
      s.log.any (·.messages.contains (announce "事件" ["自杀","发生"])))
    checkRule "MZ AI" ((callIncident c "自杀").length == 1 && (callIncident c "灭绝之火").isEmpty)
    let key := {c with y := "MZ.R1"}
    checkRule "MZ 附着" (currentRole key {b with ex := [(1,"医生")]} "医生" == some "关键人物")
  if c.m == "BTX+" then
    let b : Board := {loc := [("女学生","学校")],tokens := [(("女学生","友"),2)]}
    let p : Core := {board := b}
    checkRule "因果残片" (grants c p false == (false,false) &&
      grants c {p with prev := some b} false == (true,false) &&
      grants c {p with prev := some {b with dead := ["女学生"]}} false == (false,true))
    let mimic := Casting.mk "模仿犯" none (some "都市") []
    let c' := {c with roster := mimic::c.roster,extra := {c.extra with copy := some "女学生"}}
    let converted := {c' with extra := {c'.extra with t := some "模仿犯"}}
    checkRule "先复制再转换" ((validate c').toOption.isSome && (validate converted).toOption.isSome &&
      c'.originalRole mimic == some Config.common && converted.originalRole mimic == some ⟨"因果残片",none⟩ &&
      currentRole converted {} "女学生" == some "平民" && correct converted ("模仿犯","单") "平民")
    checkRule "转换双答案" (correct c ("女学生","单") "因果残片" && correct c ("女学生","单") "平民")
  if c.m == "FS" then
    let b : Board := {loc := [("医生","医院")],dead := ["医生"]}
    let (q,ms) := loopEnd c {board := b,day := 1}
    checkRule "亲友揭示" (q.demands.contains "失败" && ms.contains (announce "揭示" ["医生","亲友"]))
    let p := (restore c {q with loop := 2,prev := some b}).1
    checkRule "揭露史" (bag (openingRequests c p) (.add ("医生","友")) == 1)
  if c.m == "LL" then letters c
  if c.m == "AHR" then ahr c
  if c.m == "WM" then wm c

def main : IO Unit := do
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "测试输入")
  for row in rows do
    let .ok c := Wire.decode row | throw (IO.userError "制作表")
    duel c
    extraCases c
    IO.println s!"{c.m} 通过"
