import Protagonist.ModuleSupport

/-! 撤除“有正希者都有位置”后的独立分表反例。合成盘只检验域和分支，
    不声称候场希在正式游戏中可达。原史另由 ModuleMatrix 核对。 -/
namespace Audit.EntityCase
open Joint Joint.ModuleSupport

def plan : Structure := {y := "LL.R5", x := ["LL.R8"]}
def header : Header := ⟨"LL",1,1,0,none,[],[],[],[]⟩

def checkCase (names : List String) (host entity role : String) (board : Panel)
    (blocked : Bool) : IO Unit := do
  let before := {board with phase := "轮末"}
  let roles : Assigned := [(host,{front:=role})]
  for (toPhase,expect) in [("C推理",!blocked),("决战准备",blocked)] do
    let r : Read := ⟨3,before,("盘面",["阶段","=",toPhase,";"]),{before with phase := toPhase}⟩
    let c : Context := ⟨header,[r],[],[],[],[],[r]⟩
    let got := c.keep plan.y plan.x names roles none none (some plan)
    unless got == expect do throw <| IO.userError s!"{entity}/{role}/{toPhase}/{blocked}"

def run : IO Unit := do
  for (a,h) in [("临时工？","临时工"),("转校生","转校生"),("神灵","神灵"),("医生","医生")] do
    for role in ["关键人物","杀手"] do
      for hope in [false,true] do
        let stock := if hope then [((a,"希"),1)] else []
        for isDead in [false,true] do
          let p : Panel := {counters := stock, places := if isDead then [(a,"都市")] else [],dead := if isDead then [a] else []}
          checkCase [h] h a role p (hope && role == "关键人物")
  checkCase ["临时工"] "临时工" "临时工" "关键人物" {counters := [(("临时工","希"),1)]} false
  checkCase ["医生"] "医生" "临时工？" "关键人物" {counters := [(("临时工？","希"),1)]} false
  IO.println "LL.R5 合成分表 34 盘，68 个相反出口均通过"

end Audit.EntityCase

def main : IO Unit := Audit.EntityCase.run
