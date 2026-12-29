import Rules.Round
import Rules.StateView

/-! 从 lean 目录读取已有合法输入。只复用原标签，按分步公示重新检查消息。 -/
namespace MoveOrder
open Rule Rule.Machine Rule.Protocol.StateView

def readInput (rows : Array String) (line : Nat) : IO Lean.Json := do
  let some raw := rows[line - 1]? | throw (IO.userError s!"缺少第 {line} 行")
  IO.ofExcept (Lean.Json.parse raw)

def runCase (file : String) (line : Nat) (before : List String)
    (after : Option String) (chosen : Option String) (extraLine : Nat := 0) : IO Unit := do
  let rows := (← IO.FS.readFile s!"audit/joint/{file}.jsonl").splitOn "\n" |>.toArray
  let config ← IO.ofExcept ((← readInput rows line).getObjVal? "config")
  let mut s ← IO.ofExcept (Flow.beginGame Round.program Round.extra config)
  let inputs := [line + 1] ++ (if extraLine == 0 then [] else [extraLine])
  for i in inputs do
    let labels ← IO.ofExcept ((← readInput rows i).getObjValAs? (List Lean.Json) "labels")
    for j in labels do
      s ← IO.ofExcept (Protocol.takeStep Round.program s j)
  let last :: prior :: start :: _ := s.log.reverse | throw (IO.userError "缺少两次提交")
  let firstLoc ← IO.ofExcept ((board prior.after).getObjVal? "loc")
  let finalLoc ← IO.ofExcept ((board last.after).getObjVal? "loc")
  unless field start.after "loc" == field prior.after "loc" &&
      firstLoc == field prior.after "settledLoc" && firstLoc != field prior.after "loc" &&
      (items last.after "settledLoc").isEmpty && finalLoc == field last.after "loc" do
    throw (IO.userError s!"{file} 第 {line} 行冻结或公示位置错误")
  let board := fun (xs : List String) => if xs.isEmpty then [] else [("盘面",xs)]
  let second := board (match after with
    | some z => ["角色","从者","=",z,"活",";"]
    | none => [])
  let ack := chosen.toList.map fun a => ("跟随",[a])
  for i in ["0","1","2"] do
    let m := project i prior.messages
    let n := project i last.messages
    unless m == board before && n == second ++ ack do
      throw (IO.userError s!"{file} 第 {line} 行席 {i}，先 {repr m} 后 {repr n}")
  unless (project "J" last.messages).all (fun m => m.1 != "跟随") do
    throw (IO.userError "跟随回执泄露")
  IO.println s!"通过 {file} 第 {line} 行，{s.log.length} 步"

/-- 孤守把从者也列为直接目标。其直接去向不能在跟随前显示。 -/
def isolation : IO Unit := do
  let rows := (← IO.FS.readFile "audit/joint/choice-outside-observations.jsonl").splitOn "\n" |>.toArray
  for (line,moved) in [(53,"偶像"),(67,"媒体人")] do
    let config ← IO.ofExcept ((← readInput rows line).getObjVal? "config")
    let mut s ← IO.ofExcept (Flow.beginGame Round.program Round.extra config)
    let labels ← IO.ofExcept ((← readInput rows (line+1)).getObjValAs? (List Lean.Json) "labels")
    for j in labels.take 41 do
      s ← IO.ofExcept (Protocol.takeStep Round.program s j)
    let last :: prior :: _ := s.log.reverse | throw (IO.userError "缺少孤守跟随")
    for i in ["0","1","2"] do
      let [("盘面",before)] := project i prior.messages | throw (IO.userError "孤守实移未发布")
      let [("盘面",after),("跟随",["大人物"])] := project i last.messages
        | throw (IO.userError "孤守跟随次序")
      unless before.contains "大人物" && before.contains "大小姐" && before.contains moved &&
          !before.contains "从者" && after.contains "从者" && !after.contains "大人物" &&
          !after.contains "大小姐" && !after.contains moved do
        throw (IO.userError s!"孤守实移错位 {repr before} {repr after}")
    IO.println s!"孤守第 {line} 行两次发布通过"

def check : IO Unit := do
  isolation
  let row := fun (a z : String) => ["角色",a,"=",z,"活",";"]
  let pair := fun (a b : String) => row "大人物" a ++ row "大小姐" b
  runCase "choice-visibility" 53 (row "大小姐" "医院") (some "医院") none 59
  runCase "choice-visibility" 63 (pair "学校" "医院") (some "学校") (some "大人物") 69
  -- 五强制按来源反向插入，两个参数槽依次是大小姐、大人物。
  runCase "choice-events" 141 (pair "学校" "医院") (some "学校") (some "大人物")
  runCase "choice-events" 152 (pair "医院" "学校") (some "医院") (some "大人物")
  runCase "choice-outside-move" 29 (pair "学校" "医院") (some "医院") (some "大小姐")
  runCase "choice-outside-move" 40 (pair "医院" "学校") (some "学校") (some "大小姐")
  -- 同一实移与同一选择，前者因信件直接指定从者而禁移，后者只跟随。
  let later := row "大小姐" "都市" ++ row "女学生" "神社"
  runCase "choice-outside-move" 1 later none (some "大小姐")
  runCase "choice-outside-move" 15 later (some "都市") (some "大小姐")

end MoveOrder

def main : IO Unit := MoveOrder.check

