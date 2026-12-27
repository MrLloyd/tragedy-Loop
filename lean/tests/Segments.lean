import Model
import Adapter
open Lean Forward

def requireCase (b : Bool) (name : String) : IO Unit :=
  unless b do throw (IO.userError name)

def localState (c : Config) (board : Board) (phase : String) (work : List Frame) : State :=
  {config := c, now := {board,day := 1,phase,pc := .active,leader := some 0,stack := work ++ [job (.action .exitStep),job .optional]}}

def untilTail (s : State) : IO State := do
  let mut t := s
  for _ in [:80] do
    if t.now.stack.head? == some (job (.action .exitStep)) then return t
    let .ok [u] := successors t 0 1 | throw (IO.userError s!"无后继 {repr t.now.stack.head?}")
    t := u
  throw (IO.userError "测试未抵达步骤尾")

def homicide (c : Config) (r : String) (x := 2) : IO Unit := do
  let b : Board := {meter := some x,loc := [("医生","医院"),("职员","医院"),("男学生","学校")],roles := [("职员",⟨r,none⟩)],tokens := [(("医生","不安"),5)]}
  let d : Day := ⟨1,"猎奇杀人","","MC.E8","医生",""⟩
  let s := localState {c with calendar := [d]} b "7" [job (.incident .event)]
  let u ← untilTail s
  let p := u.now
  requireCase (p.board.meter == some (x+2) && (p.past "发生").length == 1 && p.board.dead == ["职员"]) "发生与首段"
  let cut := r == "关键人物"
  requireCase ((p.past "事件完成").length == (if cut then 0 else 1) && p.demands.contains "失败" == cut &&
    (p.past "中断").length == (if cut then 1 else 0) && p.board.count "医生" "不安" == (if cut then 5 else 0)) "中断或完成"
  requireCase (decide p.used.Nodup) "重复提交"

def curse (c : Config) (r : String) (copies guard : Nat) : IO Unit := do
  let c := {c with roster := ⟨"UP主",some ⟨r,none⟩,some "远方",[]⟩::c.roster}
  let b : Board := {loc := [("UP主","远方")],ex := (List.range copies).map (fun i => (i+1,"UP主")),tokens := [(("UP主","护"),guard)]}
  let t ← untilTail (localState c b "9" [job (.phase .dusk)])
  let p := t.now
  let dead := copies > guard
  let cut := decide dead && r == "关键人物"
  requireCase (p.board.dead == (if dead then ["UP主"] else []) && p.board.count "UP主" "护" == 0) "诅咒重数"
  requireCase (p.board.ex.length == copies && p.board.ex.all (·.2 == if cut then "UP主" else "库存")) "诅咒去向"
  let trace := t.log.map (fun e => (e.after.board.dead,e.after.board.ex))
  requireCase (trace.contains (p.board.dead,b.ex) && p.demands.contains "失败" == cut) "死亡先于取下"

def friend (c : Config) : IO Unit := do
  let b : Board := {loc := [("刑警","医院")],meter := some 0,roles := [("刑警",⟨"深潜者",none⟩)],tokens := [(("刑警","友"),5),(("刑警","护"),1)]}
  let s := localState c b "6" [job .optional]
  let use := Label.pick ["0"] (.choice "友好" ["刑警","2","医院","","刑警"])
  let .ok next := step {s with now := {s.now with board := {b with roles := [("刑警",Config.common)]}}} use
    | throw (IO.userError "友好声明")
  let t ← untilTail next
  requireCase (t.now.board.count "刑警" "护" == 1 && t.now.times "0" "刑警" "2" "轮" == 1 &&
    !(friendly c t.now "0").contains (.choice "友好" ["刑警","2","医院","","刑警"])) "零效果也完成"

def main : IO Unit := do
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "测试输入")
  for j in rows do
    let .ok c := Wire.decode j | throw (IO.userError "制作表")
    for e in c.events do
      let (head,tail) := segments e.kind
      let b : Board := {loc := [("医生","医院"),("职员","医院"),("护士","神社")]}
      for part in head::tail do
        let opts := eventPart c {board := b} e.key "首次" "医生" "实" "" part
        requireCase (part != .«空» && !part.text.isEmpty) (e.key ++ " 空段")
        for opt in opts do
          requireCase (opt.follow.isNone && compatible opt.moves) (e.key ++ "/" ++ part.text)
        if [Segment.«阴谋活动»,.«空想事件»].contains part then
          requireCase (opts.length >= 2 && opts.all (fun o => !o.todo.isEmpty)) (e.key ++ " 子事件")
    if c.m == "MZ" || c.m == "AHR" then
      let mz := c.m == "MZ"
      let seg := if mz then Segment.«阴谋活动» else .«空想事件»
      let code := if mz then "MZ.E11" else "AHR.E7"
      let menu := fun (b : Board) => (eventPart c {board := b} code "首次" "医生" "实" "" seg).map Part.args
      let alone : Board := {loc := [("医生","医院"),("护士","神社")]}
      requireCase (menu alone == (if mz then [["失踪"]] else [["次元歪曲"],["遗失物"]])) (code ++ " 排除无目标杀人")
      if !mz then requireCase ((menu {}).isEmpty) "空想事件全部无目标"
    if c.m == "MC" then
      homicide c "关键人物"
      homicide c "平民"
      homicide c "关键人物" 0
    if c.m == "HSA" then
      curse c "平民" 1 0
      curse c "平民" 1 1
      curse c "平民" 2 1
      curse c "关键人物" 1 0
    if c.m == "WM" then friend c
  IO.println "事件段名、MC、HSA、WM 通过"
