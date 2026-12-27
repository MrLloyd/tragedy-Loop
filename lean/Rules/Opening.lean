import Rules.Cycle

namespace Rule.Round
open Casting Deal History Flow Stock

def atOpen := v "开轮卡"
def restoredFriends := keep "开轮卡" live cardT
  (both ((current atOpen).eq (role "亲友")) ((f "oldFriends").has atOpen))
def karmic := keep "开轮卡" live cardT
  (every [f "hasPrev",hasAny (f "x") ["BTX.R6","BTX+.R6"],lt (.n 0) (prevF atOpen)])
def openingRequests :=
  initialRequests.1.cat ((flat "开轮卡" restoredFriends countT (add atOpen "友" 1)).cat
    (flat "开轮卡" karmic countT (add atOpen "不安" 2)))
def mcBegin := every [owns "MC.R12",f "hasPrev",le (get (f "prevMeter") (.n 0)) (.n 2)]
def detail :=
  let ordinary := restoredFriends.cat
    ((keep "开轮卡" live cardT (atOpen.eq (card "黑猫"))).cat
      (keep "开轮卡" live cardT (atOpen.eq (card "学者"))))
  let tags := collect "开轮卡" ordinary textT (Dusk.label atOpen (current atOpen) "加")
  let further := collect "开轮卡" karmic textT (join (txt "因果线/") (join (text atOpen) (txt "/加")))
  Dusk.backstage ((tags.cat further).cat (.cond mcBegin (fields [txt "MC.R12/槽"]) args0))
def followDeath :=
  let k := v "附身源"
  let a := v "上轮死亡"
  let xs := keep "附身源" (klist "规则" ["MZ.R1","MZ.R11"]) ruleT (selected.has k)
  let prior := keep "上轮死亡" live cardT ((f "prevDead").has a)
  flat "附身源" xs (seqT textT) (collect "上轮死亡" prior (seqT textT) (fields [text k,text a]))
def mustChoose := either hasScholar (no (empty followDeath))
def startingMenu :=
  let ks := E.cond hasScholar (klist "文本" ["友","不安","密"]) (fields [txt ""])
  let head := E.cond hasScholar (fields [v "学者项"]) args0
  let more := E.cond (empty followDeath) (grantOne args0) followDeath
  flat "学者项" ks optionT (collect "附身项" more optionT (act "轮初强制" (head.cat (v "附身项"))))
def pendingHost :=
  let a := v "附身卡"
  flat "附身卡" live placeT (.cond (x.second.has (text a)) (grantOne (fromCard a)) (.empty .seq placeT))
def opening : List Node :=
  [std "轮初强制" 10 (stashed ++ [("adds",openingRequests),("attachment",.empty .seq placeT)])
     silent (next "轮初提交") (guard := no mustChoose),
   std "轮初强制" 10 (stashed ++ [("adds",openingRequests.cat initialRequests.2),("attachment",pendingHost)])
     privateArgs (next "轮初提交") (.select author startingMenu) "choice" (guard := mustChoose),
   std "轮初提交" 11 (submitted ++
     [("meter",.cond mcBegin (Dusk.up (.n 1)) (f "meter")),("raises",either (f "raises") mcBegin),
      ("attached",(f "attached").cat (f "attachment"))]) detail (next "轮初尾"),
   std "轮初尾" 12 stockClear silent (next "轮初步尾"),
   std "轮初步尾" 13 [] silent (next "轮初任意")]

def hostOptions (key who : String) : E :=
  let a := v "咒术人"
  let z := v "初版图"
  let allow := both (selected.has (rule key)) (no ((f "openDone").has (txt key)))
  -- HSA.R3/R12 的放置对象是初区版图。持有者由制作表给出，未登场仍有初区。
  let available := anyOf "咒术人" roles
    (both (a.second.eq (single (role who))) ((atStart a.first).eq z))
  let choices := collect "初版图" (keep "初版图" boards areaT available) optionT
    (act key (fields [text z]))
  .cond allow choices (.empty .seq optionT)
def hostMenu := endOption.cat ((hostOptions "HSA.R3" "鬼魂").cat (hostOptions "HSA.R12" "魔女"))
def hostEnd := x.first.eq (txt "结束")
def fromMenu :=
  let a := v "初附着"
  keep "初附着" allBoards placeT (x.second.has (text a))
def hostPatch : Patch :=
  [("phase",.cond hostEnd (txt "1") (f "phase")),("openingKey",x.first),("attachment",fromMenu),
   ("serial",.cond hostEnd (f "serial") nowId),("sources",.cond hostEnd (f "sources") (grantOne nowId))]
def hostStage : List Node :=
  [std "轮初任意" 14 hostPatch (choice author ((grantOne x.first).cat x.second))
     (fork hostEnd "登场" "轮初附身提交") (.select author hostMenu) "choice",
   std "轮初附身提交" 60 (register ++ [("attached",(f "attached").cat (f "attachment"))]) silent
     (next "轮初附身尾"),
   std "轮初附身尾" 61 (stockClear ++ [("openDone",(f "openDone").cat (grantOne (f "openingKey")))])
     silent (next "轮初附身完成"),
   std "轮初附身完成" 62 [] silent (next "轮初步尾")]
def openRow : Row :=
  [("openDone",.many .seq textT []),("openingKey",.key "文本" ""),("attachment",.many .seq placeT [])]
def openBudget : List (Nat × List String) :=
  [(10,["attachment"]),(11,["meter","raises","attached"]),(14,hostPatch.map Prod.fst),
   (60,["used","attached"]),(61,"openDone" :: stockClear.map Prod.fst),(62,[])]
end Rule.Round

