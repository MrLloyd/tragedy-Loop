import Rules.Placement
import Rules.Dusk
namespace Rule.Round
open Casting Deal History Flow Stock

def hasAny (xs : E) (ks : List String) :=
  someOf (ks.map fun k => xs.has (rule k))
def atStart (a : E) :=
  let q := v "初卡"
  let found := keep "初卡" roster castT (q.first.eq a)
  let first := E.fold "原位" "初区" found (.lit (.null areaT)) (castOrigin (v "原位"))
  E.cond (a.eq (card "临时工？")) (area "都市")
    (get (.cond (a.eq (card "手下")) (f "henchman") first) (area "候场"))
def sumOf (s : String) (xs x : E) := E.fold s ("累计." ++ s) xs (.n 0) (.bin .add (acc s) x)
def areaPlot := Death.areaPlot
def bodies := keep "尸" (f "dead") cardT (neg (atArea (v "尸")) (area "移除"))
def residents := live.cat bodies
def occurred (codes : List String) :=
  anyOf "预定" calendar (both ((f "inLoop").has (v "预定").first)
    ((klist "事件" codes).has (dayEvent (v "预定"))))
def lastDay := (f "day").eq (f "days")
def endReason (k : E) : E :=
  let a := v "条件卡"
  let original := fun r => anyOf "条件卡" roles
    (every [a.second.eq (single (role r)),boards.has (atStart a.first),le (.n 2) (areaPlot (atStart a.first))])
  let keyed := fun r xs => anyOf "条件卡" xs
    (both ((current a).eq (role r)) (le (.n 2) (localPlot a)))
  let ocd := every [ordinary a,(castFace a).eq (.un .just (single (role "强迫症"))),
    (source a).has ((rule "AHR.R3").pair (.n 1)),residents.has a.first,
    le (.n 3) (.bin .add (localPlot a.first) meter)]
  let rules : List (List String × E) := [
    (["FS.R1"],original "主谋"),(["FS.R2"],le (.n 2) (areaPlot (area "学校"))),
    (["BTX.R1","BTX+.R1","LL.R1"],keyed "关键人物" live),
    (["BTX.R2","BTX+.R2","WM.R2","LL.R3"],original "魔女"),
    (["BTX.R3","BTX+.R3"],anyOf "预定" calendar (both ((f "inLoop").has (v "预定").first)
       (anyOf "蝶" incidents (both ((incidentTitle (v "蝶")).eq (txt "蝴蝶效应"))
         ((incidentId (v "蝶")).eq (dayEvent (v "预定"))))))),
    (["BTX.R4","BTX+.R4","MZ.R4"],le (.n 2) (areaPlot (area "神社"))),
    (["MZ.R2"],keyed "忍者" residents),
    (["MZ.R3"],anyOf "明示" (f "revealed") ((klist "身份" ["主谋","不安定因子","魔术师"]).has (v "明示").second)),
    (["MZ.R8"],le live.size (.n 6)),(["MC.R1"],le (.n 3) meter),(["MC.R2"],le meter (.n 1)),
    (["MC.R5"],le (sub (f "loop") (.n 1)) (areaPlot (area "学校"))),
    (["MC.R10"],le (.n 12) (sumOf "条件卡" live (uneasy a))),
    (["WM.R1"],le (.n 5) (keep "条件卡" live cardT (le (.n 1) (localPlot a))).size),
    (["WM.R3"],le meter bodies.size),(["WM.R4"],le meter (areaPlot (area "神社"))),
    (["WM.R5"],f "raises"),(["AHR.R1"],occurred ["AHR.E9","AHR.E10"]),
    (["AHR.R3"],E.bind "槽表" Casting.slots (anyOf "条件卡" roster ocd)),(["AHR.R4"],no inner),
    (["AHR.R5"],either (le (f "loop") bodies.size) (le (.n 3) bodies.size)),
    (["LL.R4"],occurred ["LL.E10","LL.E2"])]
  someOf (rules.map fun (ks,c) => both ((klist "规则" ks).has k) c)

def join := E.bin .joinText
def deadFriends := keep "亡友" (f "dead") cardT ((current (v "亡友")).eq (role "亲友"))
/-- FS.I2 读取本局揭露史。轮内公开与轮末揭示都计入，下一轮由
    restoredFriends 再交在场亲友，忍者冒称不授予亲友能力。 -/
def friendHistory :=
  let reports := keep "公开记录" (f "revealed") (.pair cardT roleT)
    ((v "公开记录").second.eq (role "亲友"))
  unique ((f "oldFriends").cat ((fieldsOf "曾报亲友" reports cardT).cat deadFriends))
def reasons :=
  let a := v "亡者"
  let gone := keep "亡者" (f "dead") cardT ((klist "身份" ["亲友","巫师","爱丽丝"]).has (current a))
  let ys := get (f "roundRule") (f "y")
  let selectedHere := (grantOne ys).cat (f "x")
  let ks := keep "判定项" selectedHere ruleT (endReason (v "判定项"))
  (collect "判定条" ks textT (text (v "判定条"))).cat
    (collect "亡者" gone textT (join (text a) (join (txt "/") (text (current a)))))
def causes := expr "G9.轮末依据"
def failure := txt "失败"
def recordLoss (g : E) := E.cond g (unique ((grantOne failure).cat (f "demands"))) (f "demands")
def failureMsg (g : E) (reported : E := (f "demands").has failure) :=
  E.cond (both g (no reported)) (Finale.publicMsg "失败" args0) silent
def finalMessages :=
  let friends := flat "亡友" deadFriends msgT (Finale.publicMsg "揭示" (fields [text (v "亡友"),txt "亲友"]))
  -- 轮末前主死与失败并存时，死时失败仅内部登记，不能抵扣独立轮末公告。
  let reported := both ((f "demands").has failure) (no Stock.loss)
  let reasons := E.cond (empty causes) silent
    ((failureMsg (.b true) reported).cat (grantOne (msg author "轮末失败依据" causes)))
  friends.cat reasons
def reward := both (moduleIs "WM") (le (.n 2) meter)
def rewardMsg :=
  let xs := keep "公开X" rules Constants.ruleRowT ((nth (f "x")).eq (.un .just (ruleId (v "公开X"))))
  let info := collect "规则X" xs textT (ruleTitle (v "规则X"))
  (choice people (fields [x.first])).cat
    (.cond (x.first.eq (txt "获得")) (grantOne (msg people "X" info)) silent)
def route := expr "G11.轮末分流"
def isNext := route.eq (txt "下一轮")
def isDuel := route.eq (txt "决战准备")
def eligibility := expr "LL.资格"
def cReasoning := both isDuel (anyOf "席与号" Finale.indexed
    (both ((Finale.letterOf (v "席与号")).eq (txt "C")) (no (eligibility.has (v "席与号").first))))
def winNow := E.cond (empty (f "winners"))
    (.cond (route.eq (txt "胜利")) eligibility (.cond (route.eq (txt "J胜")) author noSeats)) (f "winners")
def phaseAfter := E.cond (no (empty winNow)) (txt "终局")
    (.cond isNext (txt "商议") (.cond cReasoning (txt "C推理") (txt "决战准备")))
def endPatch : Patch :=
  [("phase",phaseAfter),("eligible",.cond isDuel eligibility (f "eligible")),
   ("loop",.cond isNext (expr "G5.下一轮") (f "loop"))]
def endNodes : List Node :=
  [std "轮末" 80 [("demands",recordLoss (no (empty causes))),
       ("oldFriends",friendHistory)]
       finalMessages (next "奖励"),
   std "奖励" 81 [] rewardMsg (next "快照") (.select people ((singleton "放弃").cat (singleton "获得")))
     "choice" (guard := reward),
   std "奖励" 81 [] silent (next "快照") (guard := no reward),
   std "快照" 82 (patch prevWrites) silent (next "分流"),
   std "分流" 83 endPatch (Finale.finishMsg winNow)
     [(no (empty winNow),.endGame winNow),(every [empty winNow,isNext,hand],jump "手下初区"),
      (every [empty winNow,isNext,no hand],jump "商议"),
      (both (empty winNow) cReasoning,jump "整组推理"),
      (every [empty winNow,isDuel,no cReasoning],jump "决战准备")]]

def cycleBudget : List (Nat × List String) :=
  [(80,["demands","oldFriends"]),(81,[]),(82,prevWrites.map Write.field),(83,endPatch.map Prod.fst)]
def cycleRow : Row :=
  [("oldFriends",.many .seq cardT []),("roundRule",.null ruleT),("revealed",.many .seq (.pair cardT roleT) [])]
def cycleRoots := [pureDef "G9.轮末依据" (seqT textT) reasons]

end Rule.Round

