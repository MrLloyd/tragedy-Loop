import Model
import Adapter
open Lean Forward

def ensure (name : String) (v : Bool) : IO Unit := do
  unless v do throw (IO.userError name)

def firstRun (s : State) : IO State := do
  let mut t := s
  for _ in [:50] do
    if t.now.stack.head? == some (job (.ending .snapshot)) then return t
    let .ok [u] := successors t 0 1 | throw (IO.userError s!"缺边 {repr t.now.stack.head?}")
    let .ok [l] := (instruction t).map (·.page 0 1) | throw (IO.userError "首边")
    ensure "合法标签" ((step t l).toOption == some u)
    t := u
  throw (IO.userError "未抵达检查点")

def classicConfig (c : Config) (roles : List String) : Config :=
  let actors := ["医生","护士","职员","女学生","男学生","刑警","巫女","班长","大小姐"]
  {c with extra := {},roster := (actors.zip roles).map fun (a,r) => ⟨a,some ⟨r,none⟩,some "医院",[]⟩}

def scene (c : Config) (b : Board) (phase : String) (frames : List Frame) : State :=
  {config := c,now := {day := 1,leader := some 0,board := b,phase,pc := .active,stack := frames ++ [job (.ending .snapshot)]}}

def effectCases (cfg : Config) : IO Unit := do
  let c := classicConfig cfg ["平民","平民","平民"]
  let b : Board := {loc := [("医生","医院"),("护士","医院"),("职员","都市")],tokens := [(("医院","密"),2),(("神社","密"),2),(("职员","密"),2),(("医生","友"),2)]}
  for e in c.events do
    let work := incidentJob e.key "首次" ["医生"] (segments e.kind)
    let s := scene c b "7" [job (.incident (.effect work))]
    if e.name == "蝴蝶效应" then
      ensure "3N" ((enabled s).toOption.map List.length == some 6)
    if e.name == "希望之光" || e.name == "绝望之暗" then
      let group := if e.name == "希望之光" then ["0"] else ["J"]
      let .ok ls := enabled s | throw (IO.userError e.name)
      ensure "参数席" (ls.length == 3 && ls.all fun l => match l with | .pick g _ => g == group | _ => false)
    let u ← firstRun s
    let z := u.now.board
    ensure e.key ((u.now.past "事件完成").length == 1)
    let ok := match e.name with
      | "不安扩散" => z.count "医生" "不安" == 2 && z.count "护士" "密" == 1
      | "医院事故" => z.dead == ["医生","护士"] && u.now.demands == ["主人公死亡"]
      | "失踪" => z.count (z.position "医生") "密" == b.count (z.position "医生") "密" + 1
      | "散播" => z.count "医生" "友" == 0 && z.count "护士" "友" == 2
      | "自杀" => z.dead == ["医生"]
      | "谋杀" => z.dead == ["护士"]
      | "远距离杀人" => z.dead == ["职员"]
      | "蝴蝶效应" => z.count "医生" "友" == 3
      | "邪气污染" => z.count "神社" "密" == 3
      | "希望之光" => z.count "医生" "希" == 1
      | "绝望之暗" => z.count "医生" "绝" == 1
      | _ => false
    ensure (e.key ++ e.name) ok
    IO.println e.key

def held (c : Config) : IO Unit := do
  let c := classicConfig c ["杀人狂","杀人狂"]
  let b : Board := {loc := [("医生","医院"),("护士","医院")]}
  let s := scene c b "9" [job (.phase .forced)]
  let u ← firstRun s
  ensure "独处持有者" (u.now.board.dead == ["医生","护士"] &&
    (u.now.past "完成").contains ["J","医生","杀人狂"] && (u.now.past "完成").contains ["J","护士","杀人狂"])
  let c := classicConfig c ["杀手","关键人物","主谋","传谣人","邪教徒","暴徒","亲友"]
  let b : Board := {loc := c.names.map (·,"医院"),tokens := [(("医生","密"),4),(("护士","密"),2),(("医院","密"),2),(("学校","密"),2)]}
  let s := scene c b "5" [job .optional]
  let a := ordinary c s.now "J"
  let z := ordinary c {s.now with phase := "9"} "J"
  ensure "主谋" (a.contains (.choice "能力" ["职员","密","医院","医院"]))
  ensure "传谣人" (a.contains (.choice "能力" ["女学生","不安","医院","医生"]))
  ensure "杀手" (z.contains (.choice "能力" ["医生","杀害","医院","护士"]) && z.contains (.choice "能力" ["医生","主死","医院"]))
  let card : Card := ⟨.hero 1,"禁止密谋",1,by decide⟩
  ensure "邪教徒" ((cultChoices c {b with zones := [(card,.revealed "医院")]}).length == 2)
  let u := scene c b "7" []
  let v := appendEdge u .auto (u.now.batch 0 "同批" [kill "甲" "护士",kill "乙" "巫女"],[])
  let dead ← firstRun v
  ensure "死亡触发" (dead.now.demands == ["失败"] && (loopEnd c dead.now).2.contains (announce "揭示" ["巫女","亲友"]))
  let extra := if c.m == "FS" then "FS.R6" else c.m ++ ".R11"
  let law := {c with x := [extra]}
  let ability := Label.pick ["J"] (.choice "能力" [extra,"密","","都市"])
  let .ok t := step (scene law b "5" [job .optional]) ability | throw (IO.userError extra)
  let .ok w := expand t [] | throw (IO.userError "轮限推进")
  ensure "轮限" (w.state.now.board.count "都市" "密" == 1 && !((enabled w.state).toOption.getD []).contains ability)
  if c.m == "FS" then
    ensure "暴徒特性" (ignoresFriend c b "刑警")
    ensure "R1/R2" (fails c s.now "FS.R1" && fails c s.now "FS.R2")
    for (y,base) in [("FS.R1",1),("FS.R2",2),("FS.R3",3)] do
      for n in [:3] do
        let cfg := {c with y,x := ["FS.R5"],extra := {b := some n}}
        ensure "暴徒" (cfg.slots.length == base+2+n)
      for (x,count) in [("FS.R4",2),("FS.R6",1)] do
        let cfg := {c with y,x := [x]}
        ensure "槽数" (cfg.slots.length == base+count)

def btxCases (cfg : Config) : IO Unit := do
  let m := cfg.m
  let base := classicConfig cfg ["心上人","求爱者","魔女","时间旅者","不安定因子","平民","关键人物"]
  let c := {base with x := [m ++ ".R6",m ++ ".R8"]}
  let first := {c with y := m ++ ".R1"}
  let key : Role := ⟨"关键人物",none⟩
  ensure "R1 少女" (first.castOK ⟨"女学生",some key,some "学校",[]⟩ &&
    !first.castOK ⟨"男学生",some key,some "学校",[]⟩)
  let b : Board := {loc := c.names.map (·,"医院"),tokens := [(("医生","友"),1),(("都市","密"),2),(("学校","密"),2),(("医院","密"),2),(("神社","密"),2),(("刑警","不安"),3),(("巫女","密"),2),(("护士","密"),1),(("护士","不安"),3)]}
  let p : Core := {board := b,phase := "9",day := c.days}
  for n in [1,2,4] do ensure ("末" ++ toString n) (fails c p (m ++ ".R" ++ toString n))
  for n in [5,7,9,10,12] do
    let k := m ++ ".R" ++ toString n
    ensure ("仅槽" ++ k) (!(fails c p k) && !(c.rules.filter (·.key == k)).isEmpty &&
      !({c with y := k,x := []} : Config).slots.isEmpty)
  ensure "因果线" (bag (openingRequests c p) (.add ("医生","不安")) == 0 &&
    bag (openingRequests c {p with prev := some b}) (.add ("医生","不安")) == 2)
  ensure "派生" (currentRole c b "刑警" == some "杀人狂" && currentRole c {b with tokens := []} "刑警" == some "平民")
  let derived := skills c p "男学生" "不安定因子"
  ensure "不安定因子" (derived.contains "关键人物" && derived.contains "传谣人" && currentRole c b "男学生" == some "不安定因子")
  let menu := ordinary c p "J"
  ensure "求爱者与时间旅者" (menu.contains (.choice "能力" ["护士","主死","医院"]) &&
    menu.contains (.choice "能力" ["女学生","失败","医院"]))
  let reveal : Board := {b with zones := [(⟨.author,"禁止友好",1,by decide⟩,.revealed "女学生"),(⟨.hero 0,"友好+1",1,by decide⟩,.revealed "女学生")]}
  ensure "时间旅者禁友" (bag (counters c reveal [] false) (.add ("女学生","友")) == 1)
  for (a,t) in [("护士","医生"),("医生","护士")] do
    let s := scene c b "7" []
    let v := appendEdge s .auto (s.now.batch 0 "同批" [kill "死" a,kill "死" "女学生"],[])
    let u ← firstRun v
    ensure "死亡与不死" (u.now.board.dead == [a] && u.now.board.count t "不安" == b.count t "不安" + 6)
  let some e := c.events.find? (·.name == "蝴蝶效应") | throw (IO.userError "E")
  let occurred := p.record [⟨"发生",[e.key,"1","1","黑猫"]⟩]
  ensure "发生史" (fails c occurred (m ++ ".R3") && !fails c p (m ++ ".R3"))
  if m == "BTX+" then
    let endCfg := {c with loops := 2,x := ["BTX+.R13"]}
    ensure "判定用友" (hit c p "BTX+.E4" "希望之光" "医生" "" == false && hit c {p with board := {b with tokens := [(("医生","友"),2)]}} "BTX+.E4" "希望之光" "医生" "")
    ensure "双授" (grants endCfg {p with loop := 2} false == (true,true))

def main : IO Unit := do
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "配置")
  for row in rows.take 3 do
    let .ok c := Wire.decode row | throw (IO.userError "制作")
    effectCases c
    held c
    if c.m != "FS" then btxCases c
