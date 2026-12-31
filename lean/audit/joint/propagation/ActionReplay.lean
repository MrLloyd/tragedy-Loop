import Protagonist.Action
import Protagonist.Input

/-! 只复用制作和原始标签，全部授权列及组重数由本次成功重放生成。
    判据是原标签值和正式观察，不将重放答案作为额外输入。 -/
namespace Audit.ActionReplay
open Lean Rule Rule.Machine Joint

def check (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw <| IO.userError why

def echo (x : String) : IO Unit := do
  IO.println x
  (← IO.getStdout).flush

def trace (file : String) (line len : Nat) : IO (Json × State) := do
  let lines := (← IO.FS.readFile s!"audit/joint/choice-{file}.jsonl").splitOn "\n" |>.toArray
  let c ← IO.ofExcept ((Json.parse lines[line-1]!).bind (·.getObjVal? "config"))
  let ls ← IO.ofExcept ((Json.parse lines[line]!).bind (·.getObjValAs? (List Json) "labels"))
  let init ← IO.ofExcept (Flow.beginGame Round.program Round.extra c)
  let t ← IO.ofExcept ((ls.take len).foldlM (Protocol.takeStep Round.program) init)
  check (t.log.length == len) "原标签不足"
  return (c,t)

def target (c : Json) (t : State) (seat : String) : IO Target := do
  let wire ← IO.ofExcept (Protocol.groupedView Round.program t c seat (seat == "joint") t.log.length)
  let req := (wire.setObjVal! "audience" (.str seat)).setObjVal! "authorized" (toJson (seat == "joint"))
  let .accepted q ← IO.ofExcept (intake req) | throw <| IO.userError "未受理"
  check (exactView q.target t) "入口恢复不符"
  return q.target

def before (t : State) (pos : Nat) : IO (State × Normal × Label) := do
  let some old := t.log[pos-2]? | throw <| IO.userError "旧步"
  let some e := t.log[pos-1]? | throw <| IO.userError "本步"
  let s := State.mk old.after old.next (t.log.take (pos-1))
  let some n ← IO.ofExcept (normalize Round.program s) | throw <| IO.userError "无正规形"
  return (s,n,e.label)

def ids := ["0","1","2","joint"]

/-- 特别核对点 20 的两个因子。在 H 本人列已知时先按牌面和原编号限左列。
    非本人收不到暗置私信，全部原值应被保留至下一关系。 -/
def placement (c : Json) (t : State) : IO Unit := do
  let (s,n,l) ← before t 14
  let .cross a b := n.dom | throw <| IO.userError "放置不为积"
  let (sJ,nJ,lJ) ← before t 13
  for i in ids do
    let h ← target c t i
    let rows := Action.rows h s n []
    let left := a.enumerate.filter (Action.leftOK (Action.prepare h s) n b.enumerate)
    let owner := i == "0" || i == "joint"
    check (if owner then left == [l.values.take 1] && rows == [l.values]
      else left == a.enumerate && rows == n.dom.enumerate) "暗置实例或授权"
    let seen := Action.rows h s n [l]
    check (seen == rows.filter (· != l.values)) "已访标签被重查"
    check (Action.rows h s n [⟨.draw,l.values⟩] == rows &&
      Action.rows h s n [l,⟨.auto,l.values⟩,l] == seen) "投影原值遗漏模式或重复误删"
    let fast := Action.fastRows h s n []
    check (fast.contains l.values && !(Action.fastRows h s n [l]).contains l.values)
      "提示位暗置漏掉或重复访问"
    check (Action.cardTest (Action.prepare h sJ) sJ nJ lJ.values && Action.keep h sJ nJ lJ.values)
      "J 背面不能反推编号"
    if owner then
      let silent := h.map fun v => {v with msgs := visible s v.seat}
      check ((Action.rows silent s n []).isEmpty) "若停在未递交之前，含私信的动作没有支持"
    echo s!"放置 {i} 左列 {a.card}→{left.length} 实参 {n.dom.card}→{rows.length} 提示 {fast.length}"

def inspect (c : Json) (t : State) (steps : List Nat) : IO Unit := do
  let columns ← ids.mapM (target c t)
  for j in steps do
    let (s,n,l) ← before t j
    let mut sizes := []
    for h in columns do
      check (Action.keep h s n l.values) s!"第{j}步误剪"
      let r := Action.rows h s n []
      check (r.contains l.values) s!"第{j}步未进入执行域"
      sizes := sizes ++ [r.length]
    echo s!"{j} {n.node.key}/{n.node.point} 原域 {n.dom.card} 受限 {repr sizes}"

/-- 相同逐席消息，不同的同组关系。把另一条真实原史的完整授权列拿来作目标。 -/
def paired (line pos endA endB : Nat) (privateSeat : String) : IO Unit := do
  let (a,u) ← trace "events" line endA
  let (b,v) ← trace "events" (line+14) endB
  let (s,n,l) ← before u pos
  let (r,m,k) ← before v pos
  for i in ids do
    let h ← target a u i
    let g ← target b v i
    check (h.map Joint.View.msgs == g.map Joint.View.msgs) "夹具逐席消息不一致"
    let differs := i == "joint" || i == privateSeat
    check (Action.keep h s n l.values && Action.keep g r m k.values) "真实选择被排除"
    check (Action.keep g s n l.values == !differs && Action.keep h r m k.values == !differs)
      s!"{line} {i} 同时与先后互认或越权"
    echo s!"组投影 {line} {i} 交换目标排除={differs}"

def retry : IO Unit := do
  let (c,t) ← trace "outside-observations" 81 74
  placement c t
  inspect c t [38,39,41,42,44,60,71]
  let (s,n,l) ← before t 38
  let (u,m,k) ← before t 41
  let h ← target c t "joint"
  check (l == k && n.accepts l && m.accepts l && s.now.lookup "friendUses" == u.now.lookup "friendUses" &&
    s.now.lookup "meter" != u.now.lookup "meter" &&
    Action.rows h s n [] == [l.values] && Action.rows h u m [] == [l.values]) "拒绝后重试"
  let (s,n,l) ← before t 71
  for i in ids do
    let h ← target c t i
    check (Action.rows h s n [] == (if i == "1" || i == "joint" then [l.values] else n.dom.enumerate))
      "感应选择不应跨席外泄"

def follow (file : String) (line pos : Nat) : IO Unit := do
  let (c,t) ← trace file line pos
  let (s,n,l) ← before t pos
  let old := s.now.lookup "settledLoc"
  check (old != t.now.lookup "settledLoc" && s.now.lookup "loc" != old) "跟随应读冻结直接实移"
  for i in ids do
    let h ← target c t i
    let ms ← IO.ofExcept (Action.raw s n l.values)
    check ((groupsOf h t) == groupsOf h s && (project "0" ms).any (·.1 == "跟随"))
      "跟随不是选择组"
    check (n.dom.card > 1 && Action.rows h s n [] == [l.values]) "跟随核实原人选"
  echo s!"{line} 跟随 {n.node.point} {n.dom.card}→1"

def run (args : List String) : IO Unit := do
  let use := fun tag => args.isEmpty || args.contains tag
  if use "retry" then retry
  if use "mz" then paired 1 134 148 144 "2"
  if use "ll" then paired 85 140 158 150 ""
  if use "forced" then follow "events" 141 77
  if use "isolate" then follow "outside-observations" 53 41
  if use "ai" then
    let (c,t) ← trace "ai" 1 92
    inspect c t [82,89]
  if use "move" then follow "after-placement" 1 112

end Audit.ActionReplay

def main (args : List String) : IO Unit := Audit.ActionReplay.run args
