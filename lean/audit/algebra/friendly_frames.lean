/- 旧程序对照，局部输入用于核对有后段的帧数，不由新程序导入。 -/
import Model.Engine
open Forward
def one (a : String) (r := "平民") : IO Unit := do
  let names := [a,"男学生","医生","媒体人"]
  let role := fun (n : String) => ({front := if n == a then r else "平民"} : Role)
  let c : Config := { (default : Config) with
    m := if a == "学者" then "WM" else if r == "忍者" then "MZ" else "FS"
    x := ["FS.R5","FS.R4"], d := some 1,
    calendar := [⟨1,"自杀","","FS.E5","医生",""⟩],
    roster := names.map (fun n => ⟨n,some (role n),some "医院",[]⟩),
    extra := {limit := some 2} }
  let b : Board := {loc := names.map (·,"医院"), roles := names.map (fun n => (n,role n)),
                    tokens := [((a,"友"),6),(("男学生","不安"),4)],dead := ["媒体人"],
                    meter := if a == "学者" then some 0 else none}
  let q : Core := {loop := 2,day := 1,phase := "6",board := b,leader := some 0, pc := .active,stack := [job .optional]}
  let s : State := {config:=c,now:=q}
  let args := match a with
    | "仙人" => ["医院"]
    | "妹妹" => ["医生","1"]
    | "AI" => ["1"]
    | "情报商" => ["FS.R4"]
    | "UP主" | "女学生" => ["男学生"]
    | _ => []
  let later := if a == "仙人" then "媒体人" else if a == "学者" then "1" else ""
  let label := Label.pick ["0"] (.choice "友好" ([a,"1","医院",later] ++ args))
  let mut t ← IO.ofExcept (step s label)
  for _ in [:35] do
    if t.now.stack == [job .optional] then break
    let l :: _ ← IO.ofExcept (enabled t) | throw (IO.userError "空域")
    t ← IO.ofExcept (step t l)
  IO.println s!"{a} {r} {t.log.length} 步"
def main : IO Unit := do
  for a in ["仙人","妹妹","AI","UP主","情报商","学者","女学生"] do
    try one a
    catch e => IO.println s!"{a} {e}"
  one "职员" "忍者"
