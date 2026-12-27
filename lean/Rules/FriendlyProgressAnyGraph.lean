import Rules.FriendlyProgressTail
import Rules.AgreeExit
import Rules.ProgressFrame

namespace Rule.Friendly.Evidence.Phase
open Space Safety Cost Machine Casting Round Agree
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

/-- 按所有实际出边作反向闭包。事件段既可从日历进入，又可由 AI 调用。 -/
def interior := ["任意步尾","余段复核","任意完成后","御神木尾","拒绝判定","友好完成","友好巫师升槽",
  "妹妹外层完成","妹妹外层巫师升槽","友好返回","妹妹外层返回","任意完成","尸密尾","御神木提交",
  "五任意","六友好","妹妹内调","友好后段","友好续尾","妹妹外层续尾","友好巫师提交","友好触发增加",
  "友好触发死亡","友好死时尾","友好死时再","妹妹外层巫师提交","妹妹外层触发增加","妹妹外层触发死亡",
  "妹妹外层死时尾","妹妹外层死时再","任意提交","任意死时尾","任意死时再","尸密提交","五步尾",
  "六步尾","友好续行","友好提交","异界复活","异界提交","异界死时尾","异界死时再","友好续提交",
  "妹妹外层续提交","友好死时","友好死时提交","妹妹外层死时","妹妹外层死时提交","九任意","任意死时",
  "任意死时提交","尸密","五尾","六尾","友好发动","异界死时","异界死时提交","友好续成","妹妹外层续成",
  "九步尾","五提交","六提交","七调用","忍者替换","公开异规","转附","调槽尾","友好复活","复活尾",
  "九强制","九附身续","九强制完成","九完成后","五强制","六强制","调槽提交","友好复活提交",
  "九附身尾","九强制提交","九强制死时尾","九强制死时再","学者调槽","九附身提交","九附身死时","九附身死时提交","九附身死时尾",
  "九附身死时再","九参数","九强制死时","九强制死时提交","九日槽尾","九前步尾","九日槽","九取下"]

inductive Zone
 | outside | shared | inside
 deriving BEq, DecidableEq

def sharedKeys := "七虚位" :: ((List.range 6).flatMap fun i =>
  let addr := fun k => Event.address k i
  [addr "七段",addr "七提交",addr "七死时",addr "七死时" ++ "提交",addr "七死时" ++ "尾",addr "七死时" ++ "再",
    addr "七返回",addr "七续"])

def zone (k : String) : Zone :=
  if interior.contains k then .inside
  else if sharedKeys.contains k
  then .shared else .outside

def Accept (s : State) := ∃ x, x ∈ ["5","6","9"] ∧ s.now.lookup "phase" = some (.key "文本" x)
def Valid (s : State) : Zone → Prop
  | .outside => True
  | .shared => Accept s ∨ s.now.lookup "called" = some (.b false)
  | .inside => Accept s

def keeps (n : Node) (k : String) :=
  !((n.effect.pre ++ n.effect.patch).map Prod.fst).contains k

def starts (h : E) : E → Bool
  | .cond x _ (.lit (.b false)) => sameE x h
  | _ => false
def ends (h : E) : E → Bool
  | .cond _ y (.lit (.b false)) => sameE y h
  | _ => false

def win := E.call "LL.验锁" (f "phase")
def stay := both (empty win) (no Stock.anyDemand)
def tailValue := E.cond (empty win) (.cond Stock.anyDemand (txt "轮末") (f "phase")) (txt "终局")
def onEnd (phase : String) := E.cond Friendly.isEnd (txt phase) (f "phase")
def ready (n : Node) :=
  (n.effect.pre.all fun w => w.1 == "finaleRecords") && (grant program.schema n.point .now "phase").isSome
def within (n : Node) (g : E) : Bool :=
  keeps n "phase" ||
    (ready n && (containsWrite n.effect.patch "phase" (onEnd "6") ||
     (containsWrite n.effect.patch "phase" Friendly.sixPhase && starts (no Friendly.isEnd) g) ||
     (containsWrite n.effect.patch "phase" tailValue && starts stay g)))

def check (n : Node) (g : E) : Zone → Zone → Bool
  | _, .outside => true
  | .outside, .inside => containsWrite n.effect.patch "phase" (txt "5") ||
      containsWrite n.effect.patch "phase" (txt "9")
  | .outside, .shared => containsWrite n.effect.patch "called" (.b false)
  | .inside, .inside => within n g
  | .inside, .shared => keeps n "phase"
  | .shared, .inside => keeps n "phase" && ends Event.called g &&
      (grant program.schema n.point .now "called").isSome
  | .shared, .shared => keeps n "phase" && keeps n "called"

def route (n : Node) (g : E) : Target → Bool
  | .done => true
  | .nested => false
  | .jump k => check n g (zone n.key) (zone k)

def allGood (n : Node) := n.effect.exits.all fun r => route n r.1 (target r.2)

set_option maxHeartbeats 5200000 in
theorem checked : program.nodes.all allGood = true := by decide +kernel

end Rule.Friendly.Evidence.Phase
