import Protagonist.PlotGiftGate

/-! 对全图作反向阶段核查。允许无关的尾点和初点，不从阶段读值臆造具体动作。
    第五阶段的合法声明只把与该声明相同的友好资格传到实际读点。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power Rule.Round Rule.Event.Evidence
  Rule.Friendly Rule.Friendly.Evidence.Gift
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

def inFive := ["首队长","轮前","手下初区","字母","商议","复原","整组推理","决战准备","答题","判定",
  "五强制","五提交","五尾","五步尾","轮末","五任意","奖励","任意提交","拒绝判定","快照","任意完成",
  "任意死时","友好发动","任意步尾","分流","余段复核","任意完成后","任意死时尾","任意死时提交","友好提交",
  "尸密","任意死时再","友好后段","尸密提交","友好完成","友好续行","尸密尾","友好触发死亡","友好触发增加",
  "友好巫师升槽","妹妹外层续成","忍者替换","学者调槽","转附","公开异规","友好死时","友好返回","友好巫师提交",
  "妹妹外层续提交","友好续成","调槽提交","友好死时尾","友好死时提交","妹妹外层续尾","友好续提交","调槽尾",
  "友好死时再","妹妹外层完成","友好续尾","妹妹外层触发死亡","妹妹外层触发增加","妹妹外层巫师升槽",
  "妹妹外层死时","妹妹外层返回","妹妹外层巫师提交","妹妹外层死时尾","妹妹外层死时提交","妹妹外层死时再"]

def existing : E → Bool
  | .lit (.key _ k) => k != "5"
  | .field .now k => k == "phase"
  | .cond _ a b => existing a && existing b
  | _ => false

def beforeFive (n : Node) :=
  stableField n "phase" || (Rule.Source.prior n "phase" &&
    n.effect.patch.any fun a => a.1 == "phase" && existing a.2)

def restoreFive (n : Node) :=
  Agree.containsWrite n.effect.pre "phase" (txt "轮初") && !(n.effect.patch.map Prod.fst).contains "phase"

def badName (e : E) :=
  sameE e (explicit "AI") || sameE e (explicit "妹妹") || sameE e (explicit "仙人") ||
    sameE e (explicit "异界人") || sameE e (explicit "异界人" 2)

def refuses : E → Bool
  | .cond a b (.lit (.b false)) => badName a || refuses b
  | x => badName x

def takeSix := E.cond Round.isEnd (txt "6") (f "phase")

def fifthRoute (n : Node) (g : E) (k : String) :=
  (inFive.contains k || Friendly.Evidence.Phase.ends ((f "phase").eq (txt "6")) g ||
    Friendly.Evidence.Phase.ends ((f "phase").eq (txt "9")) g ||
    (Friendly.Evidence.Phase.starts Round.isEnd g && Rule.Source.has n "phase" takeSix) ||
    (activeRegion.contains n.key && (refuses g || refuses n.guard))) &&
  (!activeRegion.contains k ||
    (n.key == "五任意" && k == "拒绝判定") ||
    (activeRegion.contains n.key && (!((changes n).contains "activeUse") || n.key == "拒绝判定")))

def fifthControl (n : Node) (g : E) : Rule.Space.Cost.Target → Bool
  | .jump k => k == "五强制" || restoreFive n ||
      (beforeFive n && (!inFive.contains n.key || fifthRoute n g k))
  | _ => true

theorem fifthGraph : program.nodes.all (fun n =>
    n.effect.exits.all (fun e => fifthControl n e.1 (target e.2))) = true := by decide +kernel

end Joint.Plot
