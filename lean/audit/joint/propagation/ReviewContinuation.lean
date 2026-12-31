import Protagonist.Protocol

/-! 按真实开局和追加推进，检查恢复债清空后仍访问未读原位。
    不替换 Session 的计划字段，不改变原封存时点的断言。 -/
namespace Audit.ReviewContinuation
open Joint Lean Rule

@[noinline] def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

def line (j : Json) (n : Nat) : IO Json := do
  let [v] ← IO.ofExcept (j.getObjValAs? (List Json) "views") | throw (IO.userError "需单席")
  let msgs ← IO.ofExcept (v.getObjValAs? (List Json) "messages")
  return (j.setObjVal! "views" (toJson [v.setObjVal! "messages" (toJson (msgs.take n))])).setObjVal!
    "work" (toJson (1:Nat))

@[noinline] def issue (s : Memory) (j : Json) : IO (Session × List Json) := do
  let (some t,r) := request s j.compress | throw (IO.userError "缺失真实会话")
  check (Key.fld r "status" == .str "partial" && Key.fld r "complete" == .bool false)
    s!"未按部分结果答复 {Key.fld r "status"}"
  return (t,Key.items (Key.fld r "results"))

def more (k : Nat) := Json.mkObj [("op",.str "more"),("version",toJson (2:Nat)),("work",toJson k)]

@[noinline] def recover (req : Json) (s : Session) (first : List Json) : IO (Session × Session) := do
  let app := (req.setObjVal! "op" (.str "append")).setObjVal! "version" (toJson (1:Nat))
  let (a,x) ← issue (some s) app
  check (a.version == 2 && a.turn == 1 && a.table.consumed == 1 && a.prior.isEmpty &&
    a.recovery.map (·.turn) == [0] && x == first) "同目标未恢复旧写法"
  let (b,y) ← issue (some a) (more (1:Nat))
  check (b.turn == 1 && b.table.consumed == 2 && b.backlog == 0 && y.isEmpty)
    "新计划已耗下标未复核或重复发布"
  return (a,b)

@[noinline] def advance (b : Session) (first : List Json) : IO (Session × Nat × List Json) := do
  -- 找出真实普通原位在同一查询内首次产生另一键的位置。
  let mut p := b
  let mut count : Nat := 0
  let mut extra : List Json := []
  for i in [:36] do
    let (n,z) ← issue (some p) (more (1:Nat))
    check (n.turn == i+2 && n.backlog == 0 && n.table.consumed == 2) "普通地址未推进"
    p := n
    count := i+1
    if !z.isEmpty then
      extra := z
      break
  check (!extra.isEmpty && extra.all (fun v => !first.contains v)) "缺少未轮到的第二项"
  return (p,count,extra)

@[noinline] def compare (req : Json) (a p : Session) (x extra : List Json) (count : Nat) : IO Unit := do
  let (fresh,all) ← issue none (req.setObjVal! "work" (toJson p.turn))
  let (batch,items) ← issue (some a) (more (count+1))
  check (batch.keys == p.keys && p.keys == fresh.keys && x ++ extra == all && items == extra &&
    p.turn == batch.turn && (p.saved.map Hit.writing).eraseDups == (fresh.saved.map Hit.writing).eraseDups)
    "分批、跨恢复边界、普通页或重开不同"
  IO.println s!"第 0 位重核后继续 {count} 个普通原位，首个新增键在 turn={p.turn-1}，共 {p.keys.length} 键"

@[noinline] def batches (req : Json) (s : Session) (first : List Json) : IO Unit := do
  let (u,l) ← issue (some s) ((more (3:Nat)).setObjVal! "version" (toJson (1:Nat)))
  let (v,r) ← issue none (req.setObjVal! "work" (toJson (4:Nat)))
  check (u.turn == v.turn && first ++ l == r && u.keys == v.keys &&
    u.saved.map Hit.state == v.saved.map Hit.state) "真实请求 1+3 与 4 不合"
  IO.println "原票 1+3 与 4 的历史、键与逐批输出一致"

def continuation (j : Json) : IO Unit := do
  let req ← line j 6
  let (s,first) ← issue none req
  check (s.turn == 1 && first.length == 1 && s.saved.length > 0 && s.backlog == 0)
    "首版没有从第零项获得真实停点"
  let (a,b) ← recover req s first
  let (p,count,extra) ← advance b first
  compare req a p first extra count
  batches req s first

def addresses (j : Json) : IO Unit := do
  let .accepted q ← IO.ofExcept (intake (← line j 6)) | throw (IO.userError "未受理")
  let n := 100003
  let rs : Make.Roster := ⟨[("仙人","神社")],Family.ofList [none],Family.ofList [none]⟩
  let atLayer := fun k => Make.extras q.seed rs {y := "FS.R3", x := ["FS.R6"]} k
  let some large := (atLayer n).get n | throw (IO.userError "大限度缺页")
  check ((atLayer 0).size == 1 && ((atLayer (n-1)).get n).isNone &&
    Key.fld large "limit" == toJson n) "仙人限度截断"
  for i in [:16] do
    for k in [:16] do
      check (diagonal (tri (i+k)+k) == ⟨i,k⟩) "对角调度"
  IO.println "限度 100003 与 256 处对角地址复算通过"

end Audit.ReviewContinuation

def main : IO Unit := do
  let row := (← IO.FS.readFile "audit/joint/example.jsonl").splitOn "\n" |>.head!
  let j ← IO.ofExcept (Lean.Json.parse row)
  Audit.ReviewContinuation.addresses j
  Audit.ReviewContinuation.continuation j
