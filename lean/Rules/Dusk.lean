import Rules.DeathFlow

/-! G4 来源尾，G9 日末及 G11 轮末。阶段尾检查和轮末分流分开读槽。
    G9 只由当日任意项已结束、强制与待办全部返回的出口调用。 -/
namespace Rule.Dusk
open Casting Deal

def closeTest : Formula :=
  let a := v "尾条件"
  ⟨"WM.发狂条件","尾条件",.pair .bit (.pair .bit .nat),.bit,
    .bin .and a.first (.bin .and a.second.first (le (.n 4) a.second.second))⟩

def close : Formula :=
  let done := every [v "正常出口",empty (f "demands"),empty (f "tailSegments")]
  let test := E.call closeTest.key (done.pair ((moduleIs "WM").pair Stock.meter))
  let delayed := every [done,moduleIs "LL",(f "keyDusk").has (f "day")]
  ⟨"G9.日末主死","正常出口",.bit,Death.bagTy,
    .cond (either test delayed) (Death.loss (f "serial")) Death.empty⟩

def route : Formula :=
  let a := v "终轮"
  let failed := a.first
  let wm := a.second.first
  let ex := a.second.second.first
  let left := a.second.second.second.first
  let duel := a.second.second.second.second
  let lost := E.bin .and wm (le (.n 4) ex)
  let continueGame := E.bin .and (lt (.n 0) left) (no lost)
  ⟨"G11.余轮","终轮",.pair .bit (.pair .bit (.pair .nat (.pair .nat .bit))),textT,
    .cond failed (.cond continueGame (txt "下一轮") (.cond duel (txt "决战准备") (txt "J胜")))
      (txt "胜利")⟩

/-- 锁胜与 LL 资格另在分流前和决战入口处理。LL 的 d 省略时末轮失败进资格处理。 -/
def branch : Formula :=
  let remaining := sub (f "loops") (f "loop")
  let duel := either (moduleIs "LL") ((f "d").eq (.un .just (.n 1)))
  pureDef "G11.轮末分流" textT
    (.call route.key (Stock.failed.pair ((moduleIs "WM").pair
      (Stock.meter.pair (remaining.pair duel)))))

def rise : Formula :=
  let input := v "增加"
  ⟨"G3.槽增加","增加",.pair .nat .nat,.nat,.bin .add input.first input.second⟩

def up (n : E) := Stock.mapMeter (.call rise.key (Stock.meter.pair n))
def diver := keep "死时" (f "deathOrigins") Death.originT (v "死时").second.second.second
def keyDeath := anyOf "死时" (f "deathOrigins") (v "死时").second.second.first
def failAfter := E.cond (both keyDeath (no ((f "demands").has (txt "失败"))))
  ((f "demands").cat (Death.words ["失败"])) (f "demands")
/-- 同批实际主死时只隐藏死时失败公告。冻结值已计入军人保护，failAfter 仍登记。 -/
def failMessage := E.cond (every [keyDeath,no Death.frozen.second.second,
    no ((f "demands").has (txt "失败"))])
  (Death.announce "失败" noMessages) Death.nothing
where
  noMessages := Death.words []
def diverReveal := flat "潜者" diver msgT
  (Death.announce "揭示" (fields [Deal.text (v "潜者").first,Deal.text (v "潜者").second.first]))
def diverMeter := E.cond (empty diver) (f "meter") (up diver.size)
def diverRise := either (f "raises") (no (empty diver))

def label (a r : E) (verb : String) :=
  E.bin .joinText (Deal.text a) (.bin .joinText (txt "/")
    (.bin .joinText (Deal.text r) (txt ("/" ++ verb))))
def backstage (tags : E) : E :=
  .bind "幕后项目" (unique tags) (.cond (empty (v "幕后项目")) Death.nothing
    (Death.privateJ "幕后效果" (v "幕后项目")))
def deathMessages :=
  let origin := v "死因"
  let tag := label origin.first origin.second.first
  let key := E.cond origin.second.second.first (fields [tag "失败"]) (Death.words [])
  let gain := E.cond origin.second.second.second (fields [tag "槽"]) (Death.words [])
  diverReveal.cat ((backstage (flat "死因" (f "deathOrigins") textT (key.cat gain))).cat failMessage)

/-- 来源尾按当前来源识别。完成只记一次。仍有余段的截断不触发完成。 -/
def classify : Formula :=
  let x := v "尾"
  let done := x.first
  let more := x.second.first
  let interrupted := x.second.second
  ⟨"G4.尾判","尾",.pair .bit (.pair .bit .bit),textT,
    .cond done (txt "已完成")
      (.cond more (.cond interrupted (txt "中断") (txt "续")) (txt "完成"))⟩

def mark := fields [txt "事件",Deal.text (f "serial")]
def tail : Formula :=
  let cut := either (v "锁胜") Stock.anyDemand
  let input := ((f "completed").has mark).pair ((no (empty (f "tailSegments"))).pair cut)
  ⟨"G8.事件尾","锁胜",.bit,textT,.call classify.key input⟩
def completed := E.cond ((E.call tail.key (v "锁胜")).eq (txt "完成"))
  ((f "completed").cat (.one .seq mark)) (f "completed")
def fools := keep "当事卡" (f "eventActors") cardT ((current (v "当事卡")).eq (role "愚者"))
def foolClear : E :=
  let q := v "愚者实物"
  let target := v "完成卡"
  let clear := both (q.first.second.eq (token "不安"))
    (anyOf "完成卡" fools (q.first.first.eq (fromCard target)))
  let run := both (moduleIs "MC") ((E.call tail.key (v "锁胜")).eq (txt "完成"))
  .cond run (keep "愚者实物" (f "tokens") countT (no clear)) (f "tokens")

def deathWrites : List Write :=
  [⟨"demands","G4.死时要求"⟩,⟨"meter","WM.I9/槽"⟩,⟨"raises","WM.I9/上升"⟩]
def tailWrites : List Write :=
  [⟨"completed","G8.完成登记"⟩,⟨"tokens","MC.I10/完成"⟩]

def library : Library :=
  [close,closeTest,branch,route,
   pureDef "G4.死时要求" (seqT textT) failAfter,
   pureDef "WM.I9/槽" (.opt .nat) diverMeter,
   pureDef "WM.I9/上升" .bit diverRise,
   pureDef "WM.I9/揭示" (seqT msgT) diverReveal,
   pureDef "G4.死时消息" (seqT msgT) deathMessages,
   ⟨"MC.E8/首段","杀害目标",cardT,Death.bagTy,Death.death (f "serial") (v "杀害目标")⟩,
   ⟨"G8.完成登记","锁胜",.bit,seqT (seqT textT),completed⟩,
   ⟨"MC.I10/完成","锁胜",.bit,seqT countT,foolClear⟩,
   tail,classify,rise]

end Rule.Dusk
