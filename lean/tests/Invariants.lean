import Model
import Adapter
open Lean Forward

instance (j : Program) (n : Nat) : Decidable (j.inBounds n) := by
  unfold Program.inBounds
  split <;> infer_instance

instance (n : Nat) (f : Frozen) : Decidable (f.inBounds n) := by
  unfold Frozen.inBounds
  infer_instance
instance (p : Core) (n : Nat) (f : Frame) : Decidable (f.inBounds p n) := by
  cases f <;> simp only [Frame.inBounds] <;> infer_instance
instance (p : Core) (n : Nat) : Decidable (p.references n) := by
  unfold Core.references
  infer_instance
instance (p : Core) : Decidable p.control := by
  unfold Core.control
  split <;> infer_instance
instance (b : Board) (c : Config) : Decidable (b.keys c) := by
  unfold Board.keys
  infer_instance
instance (b : Board) (c : Config) : Decidable (b.safe c) := by
  unfold Board.safe
  repeat' first | infer_instance | refine @instDecidableAnd _ _ ?_ ?_ | refine @List.decidableBAll _ _ ?_ _
  intro x
  dsimp only
  split <;> infer_instance
instance (p : Core) (c : Config) : Decidable (p.keys c) := by
  unfold Core.keys
  infer_instance

def checkAt (p : Core) (c : Config) (n : Nat) : IO Unit := do
  let point := s!"{c.m} 第 {n} 步 {p.phase}"
  unless decide (p.board.safe c) do throw (IO.userError (point ++ " 盘面"))
  unless decide (p.keys c) do throw (IO.userError (point ++ " 键"))
  unless decide (p.control) do throw (IO.userError (point ++ " 游标"))
  unless decide (p.references n) do throw (IO.userError (point ++ " 来源 " ++ reprStr p.stack))
  unless 1 ≤ p.loop && p.loop ≤ c.loops && p.day ≤ c.days do throw (IO.userError (point ++ " 轮日"))
  if let some w := outcome p then
    unless !w.isEmpty && p.lock.all (· == w) do throw (IO.userError (point ++ " 胜者"))

/-- 沿原始合法历史逐个岔开一次，走完该选择带来的整段自动边。
    放置取三处分页，其他输入在这批小配置中穷举。 -/
def alternatives (s : State) (taken : Label) : IO (Nat × Nat) := do
  let .ok inst := instruction s | throw (IO.userError "合法前缀未生成指令")
  let candidates := match inst with
    | .auto _ | .terminal => []
    | .grid _ hs ps _ _ =>
      let size := hs.length * ps.length
      ([0,size/2,size-1].flatMap (fun i => inst.page i 1)).eraseDups
    | _ => inst.labels
  let mut count := 0
  let mut edges := 0
  for label in candidates do
    if label == taken then continue
    let r ← match expand s [label] with
      | .ok r => pure r
      | .error (index,msg) =>
        throw (IO.userError s!"{s.config.m} 从 {s.log.length} 步改选 {repr label} 在 {index} 步失败 {msg}")
    let newEntries := r.state.log.drop s.log.length
    for entry in newEntries, i in [:newEntries.length] do
      checkAt entry.after s.config (s.log.length+i+1)
    count := count+1
    edges := edges+newEntries.length
  return (count,edges)

def main (args : List String) : IO Unit := do
  let .ok raw := Json.parse (← IO.FS.readFile "audit/isolated.json") | throw (IO.userError "输入")
  let .ok (.arr cases) := raw.getObjVal? "cases" | throw (IO.userError "案例")
  let mut total := 0
  let mut branches := 0
  let mut edges := 0
  for row in cases do
    let .ok data := row.getObjVal? "config" | throw (IO.userError "制作")
    let .ok c := Wire.decode data | throw (IO.userError "制作字段")
    let .ok s := initializeGame c | throw (IO.userError "初始化")
    let .ok ls := row.getObjValAs? (List Label) "inputs" | throw (IO.userError "标签")
    let .ok final := expand s ls | throw (IO.userError s!"{c.m} 重放")
    checkAt s.now c 0
    let mut priorState := s
    for entry in final.state.log, i in [:final.state.log.length] do
      if args.contains "alternatives" && entry.label != .auto then
        let (count,steps) ← alternatives priorState entry.label
        branches := branches+count
        edges := edges+steps
      checkAt entry.after c (i+1)
      priorState := {priorState with log := priorState.log ++ [entry],now := entry.after}
    total := total + final.state.log.length
    unless (outcome final.state.now).isSome do throw (IO.userError "未终局")
  if args.contains "alternatives" then IO.println s!"改选 {branches} 次，另查 {edges} 步"
  IO.println s!"{cases.size} 局，{total} 步，盘面、键、控制、来源、轮日和胜者核对通过"
