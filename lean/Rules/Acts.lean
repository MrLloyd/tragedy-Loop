import Rules.Power
import Rules.DeathTrigger

namespace Rule.Round
open Casting Deal History Flow Stock

def disposable (k : E) :=
  let n := spent (text k) "密" "轮"
  let a := v "贡献位置"
  let sitesOf := fun g => unique (collect "贡献位置" (keep "贡献位置" live cardT g) areaT (atArea a))
  let plotSites := E.cond (every [k.eq (rule "HSA.R9"),lt n (.n 2),fresh (text k) "密" "日"])
    (sitesOf (ignores a))
    (.cond (both (n.eq (.n 0)) ((klist "规则" ["MZ.R6","LL.R7"]).has k))
      (sitesOf ((current a).eq (role "不安定因子")))
      (.cond (both (n.eq (.n 0)) ((klist "规则" ["FS.R6","BTX.R11","BTX+.R11","WM.R9"]).has k))
        boards (.empty .seq areaT)))
  let z := v "可选区"
  powers "可选区" plotSites (enabled (boards.has z)
    (oneAct (text k) "密" (txt "") [text z] (targetBonus (fromArea z) (token "密"))))
def lastRule (k : E) :=
  let a := v "监视"
  let atLeastOne := anyOf "监视" live
    (both ((current a).eq (role "监视者")) (le (Dusk.totalPhysical a) (.n 1)))
  let p := someOf [
    both (k.eq (rule "HSA.R3")) (f "noHost"),
    both (k.eq (rule "AHR.R12")) (le (.n 3) meter),
    both (k.eq (rule "LL.R2")) (le (.n 2) (areaPlot (area "神社"))),
    every [k.eq (rule "LL.R4"),lastDay,atLeastOne]]
  enabled (both (fresh (text k) "主死") p)
    (oneAct (text k) "主死" (txt "") [] (effect (deaths := Death.loss nowId)))
def zombiePowers :=
  let z := v "尸区"
  let a := v "尸体"
  let dest := v "尸邻"
  let i := v "虚位号"
  let name := join (text z) (join (txt "#") (text (inc i)))
  let move := fun t payload => oneAct (txt "丧尸") "尸移" (text z) [t,text dest] payload
  let actual := powers "尸体" (f "dead") (enabled (both ((atArea a).eq z) (Dusk.zombie a))
    (powers "尸邻" (adjacent z) (move (text a) (effect (moves := grantOne (a.pair dest))))))
  let extra := enabled ((f "y").eq (rule "HSA.R1")) (powers "虚位号" (.un .range (amount (fromArea z) "密"))
    (powers "尸邻" (adjacent z) (move name (transfer (fromArea z) (fromArea dest) (token "密")))))
  enabled (both (moduleIs "HSA") (fresh (txt "丧尸") "尸移" "日"))
    (powers "尸区" boards (actual.cat extra))
def five := (f "phase").eq (txt "5")
def powersTable :=
  let a := v "操作者"
  let z := v "发动区"
  let byRole := powers "操作者" live (powers "发动区" (Dusk.origins a)
    (.cond five (everyTarget a z) (ninthTarget a z)))
  let byRule := powers "发动条文" selected
    (.cond five (disposable (v "发动条文")) (lastRule (v "发动条文")))
  together [enabled (no five) zombiePowers,byRule,byRole]
def actTable := expr "G12.J任意"
def actMenu := fieldsOf "能力行" actTable optionT
def actTaken := lookup "能力行" actTable x ((stamp (txt "") (txt "")).pair (effect (adds := noCounts)))
def powerWrites (r : E) : Patch :=
  [("adds",r.first),("removes",r.second.first),("moves",r.second.second.first),
   ("origins",r.second.second.second.first),("deathRequests",r.second.second.second.second.first),
   ("askFailure",r.second.second.second.second.second)]
def actRow : Row :=
  [("actDone",.many .seq stampT []),("pendingAct",.pair (.n 0) (.pair (.key "文本" "")
    (.pair (.key "文本" "") (.key "文本" "")))),("askFailure",.b false),("noHost",.b false)]
def actRoots : Library :=
  [⟨"G12.声明","输入",optionT,.pair stampT payloadT,actTaken⟩,
   pureDef "G12.J任意" (seqT powerT) powersTable]
def isAct := x.first.eq (txt "能力")
def isEnd := x.first.eq (txt "结束")
def isFriend := x.first.eq (txt "友好")
def actPrep :=
  let selectedUse := E.call "G12.声明" x
  stashed ++ [("pendingAct",selectedUse.first)] ++ powerWrites selectedUse.second
def guarded (g : E) (ps : Patch) : Patch := ps.map fun (k,e) => (k,E.cond g e (f k))
def submittedDeath := E.call "G3.冻结请求" (f "deathRequests")
def committedPower (target : E) : Patch :=
  let plain := (patch Death.commitWrites).filter fun r => !["tokens","demands"].contains r.1
  let status := E.cond (f "askFailure") (recordLoss (.b true)) (expr "G3.要求")
  let stock := E.cond (empty (f "deathRequests")) (expr "G3.收支") (expr "G3.护余")
  plain ++ relocated target ++ [("tokens",stock),("demands",status)]
def actCommit (follow : Bool) : Node :=
  let sel := if follow then followChosen else get (nth following) (.lit (.null cardT))
  let msgs := (expr "G3.主死公告").cat (failureMsg (f "askFailure"))
  let more := if follow then grantOne (msg people "跟随" x.second) else silent
  {key := "任意提交",point := 108, talk := discussion,
   guard := if follow then lt (.n 1) following.size else following.size.eq (.n 1),
   wire := if follow then "choice" else "",
   offer := if follow then .select people followMenu else .auto,
   effect := ⟨committedPower sel,msgs.cat more,fork (empty submittedDeath.first) "任意完成" "任意死时",
     patch Death.prepareWrites⟩}
def pendingCorpse := (f "pendingAct").second.second.second.eq (txt "尸密")
def powerClear := stockClear ++ [("deathRequests",Death.empty),("askFailure",E.b false)]
def powerRecord : Patch :=
  let u := (f "pendingAct").second.second
  [("actDone",(f "actDone").cat (grantOne (f "pendingAct"))),
   ("completed",(f "completed").cat (grantOne (fields [txt "J",u.first,u.second])))]
def returnFields := powerClear ++ guarded (no pendingCorpse) powerRecord
def powerFlow : List Node :=
  [actCommit false,actCommit true] ++ Dusk.triggerNodes "任意死时" 109 "任意完成" ++
  [std "任意完成" 111 returnFields silent
     (fork pendingCorpse "余段复核" "任意完成后"),
   std "余段复核" 111 [] silent
     (fork (either anyDemand (no (empty (f "winners")))) "任意步尾" "尸密"),
   std "任意完成后" 111 [] silent (next "任意步尾"),
   std "尸密" 112 (stashed ++ [("deathRequests",.cond (le (.n 3) allPlot) (Death.loss nowId) Death.empty)])
     silent (next "尸密提交"),
   {key := "尸密提交", point := 113,talk := discussion,
    effect := ⟨register ++ patch Death.commitWrites,expr "G3.主死公告",next "尸密尾",patch Death.prepareWrites⟩},
   std "尸密尾" 114 (powerClear ++ powerRecord) silent (next "任意完成后")]
def actBudget : List (Nat × List String) :=
  [(108,["frozenDeath"] ++ (committedPower followChosen).map Prod.fst)] ++ Dusk.triggerAccess 109 ++
  [(111,returnFields.map Prod.fst),(112,["serial","sources","deathRequests"]),
   (113,["frozenDeath","used"] ++ Death.commitWrites.map Write.field),(114,(powerClear ++ powerRecord).map Prod.fst)]
end Rule.Round

