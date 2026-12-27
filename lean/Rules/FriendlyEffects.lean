import Rules.FriendlyDeclaration
namespace Rule.Friendly
open Casting Deal History Flow Stock Round

def victim := asCard (param 0)
def secondary := asCard (param 1)
def skill (xs : List (String × Nat)) := matchesGift active.first xs
def signed := skill [("医生",1),("教师",1)]
def appraises := both (explicit "鉴别员") (neg (param 2) (txt ""))
def tokenMove (a kind : E) := value (fromCard a) (asToken kind) (.n 1)
def exchanged := both (explicit "转校生") (lt (.n 0) (count victim "密"))
def freeGuard := no (anyOf "有护" entities (lt (.n 0) (count (v "有护") "护")))
def allAmounts (a : E) := collect "清种" tokenNames countT
  (((fromCard a).pair (v "清种")).pair (rawCount a (v "清种")))
def firstOf (rows : List (E × E)) (deflt : E) :=
  rows.foldr (fun (p,t) xs => E.cond p t xs) deflt

def gains : E :=
  firstOf
    [(someOf [exchanged,skill [("教主",1),("大小姐",1),("偶像",2),("UP主",1)]],add victim "友" 1),
     (explicit "临时工？",add victim "友" 2),
     (either (explicit "媒体人") (both signed ((param 1).eq (txt "1"))),add victim "不安" 1),
     (explicit "军人",add victim "不安" 2),
     (explicit "媒体人" 2,value (asPos (param 0)) (token "密") (.n 1)),
     (explicit "上位存在",tokenMove victim (param 1)),
     (both (explicit "刑警" 2) freeGuard,add victim "护" 1),
     (appraises,tokenMove secondary (param 2))] noCounts

def deductions : E :=
  let calm := skill [("男学生",1),("女学生",1),("偶像",1),("护士",1),("UP主",1)]
  firstOf
    [(either calm (both signed ((param 1).eq (txt "-1"))),add victim "不安" 1),
     (explicit "巫女",value (pos "神社") (token "密") (.n 1)),
     (explicit "神灵" 2,value (asPos (param 0)) (token "密") (.n 1)),
     (exchanged,add victim "密" 1),
     (appraises,tokenMove victim (param 2)),
     (explicit "学者",allAmounts actor)] noCounts

def movement : E :=
  firstOf
    [(explicit "幻想",grantOne (victim.pair (asArea (param 1)))),
     (either (explicit "仙人") (explicit "小女孩" 2),grantOne (actor.pair (asArea (param 0))))]
    (.empty .seq locT)
def withoutFantasy (loc : E) : E :=
  let r := v "所处"
  .cond (explicit "幻想" 2)
    (collect "所处" loc locT (.cond (r.first.eq actor) (actor.pair (area "移除")) r)) loc
def withoutCurse := E.cond (explicit "幻想" 2)
  (collect "附位" (f "attached") placeT
    (.cond ((v "附位").eq (fromCard actor)) (pos "库存") (v "附位"))) (f "attached")
def returning : E :=
  let r := v "待取"
  let yes := every [(holder r).eq actorSeat,(zoneName r).eq (zone "已用"),
    (text (kindOf r)).eq (param 0),(text r.first.second.second).eq (param 1)]
  .cond (explicit "班长")
    (collect "待取" (f "zones") entryT (.cond yes (inHand r.first) r)) (f "zones")
def includeWhen (field : String) (test a : E) :=
  E.cond test (unique ((f field).cat (grantOne a))) (f field)
def freeAfter := includeWhen "free" (either (explicit "小女孩") (explicit "医生" 2))
  (.cond (explicit "小女孩") actor (card "住院患者"))

def chosenDay : E :=
  let row := v "日历"
  let onDay := keep "日历" calendar dayT ((text row.first).eq (param 0))
  get (nth onDay) (.pair (.n 0) (.pair (txt "") (.pair (txt "") (.pair (event "")
    (.pair (.key "当事人" "") (txt ""))))))
def titleOf (k : E) :=
  let r := v "规则名"
  E.fold "规则名" "查询名" rules (txt "")
    (.cond ((text (ruleId r)).eq k) (ruleTitle r) (v "查询名"))
def othersX := keep "非所宣" (f "x") ruleT (neg (text (v "非所宣")) (param 0))
def disclosesSelf := skill [("职员",1),("局外人",1),("临时工？",1)]
def disclosesTarget := skill [("大人物",1),("巫女",2),("教师",2),("鉴别员",2),("教主",2)]
def disclosed := E.cond disclosesSelf actor victim
def disclosureName := E.cond disclosesSelf (text actor) (param 0)
def isVirtual (k : E) := (fieldsOf "密尸名" virtualCorpses textT).has k
def disclosedRole := E.cond (isVirtual disclosureName)
  (.cond ((f "y").eq (rule "HSA.R1")) (role "丧尸") (role "平民")) (current disclosed)
def ninja := every [either disclosesSelf disclosesTarget,isLive disclosed,disclosedRole.eq (role "忍者")]
def normalDisclosure := both (either disclosesSelf disclosesTarget) (no ninja)
def announce (a r : E) := Finale.publicMsg "揭示" (fields [a,text r])
def revealedAfter (guard a r : E) :=
  E.cond guard ((f "revealed").cat (grantOne (a.pair r))) (f "revealed")
def effectMessages : E :=
  let same := keep "被复制" (allExcept live actor) cardT ((current (v "被复制")).eq (current actor))
  firstOf
    [(normalDisclosure,announce disclosureName disclosedRole),
     (explicit "模仿犯",Finale.publicMsg "同身份" (Finale.texts "同身份卡" same)),
     (either (explicit "神灵") (explicit "刑警"),
       Finale.publicMsg "当事人" (fields [param 0,text (dayActor chosenDay)])),
     (explicit "情报商",Finale.publicMsg "声明X" (fields [titleOf (param 0)]))] silent

def actionRoots : Library :=
  [pureDef "G7.增加" submitT gains,pureDef "G7.扣除" submitT deductions,
   pureDef "G7.移动" (seqT locT) movement,pureDef "G7.公开" (seqT msgT) effectMessages,
   pureDef "G7.回手" (seqT entryT) returning,
   pureDef "G7.揭示记录" (seqT (.pair cardT roleT))
     (revealedAfter (both normalDisclosure (no (isVirtual disclosureName))) disclosed disclosedRole)]

def requests : Patch := stashed ++
  [("adds",expr "G7.增加"),("removes",expr "G7.扣除"),("moves",expr "G7.移动"),("hermit",explicit "仙人")]
def writes (follow : E) : Patch :=
  submitted ++ [("loc",withoutFantasy (.call "G2.移位" ((f "moves").pair follow))),
    ("hermit",.b false),("origins",.empty .seq locT),("attached",withoutCurse),
    ("soldier",either (f "soldier") (explicit "军人" 2)),
    ("protection",includeWhen "protection" (explicit "从者") victim),
    ("eventBan",includeWhen "eventBan" (explicit "手下") actor),
    ("free",freeAfter),("zones",expr "G7.回手"),("revealed",expr "G7.揭示记录")]

def actionNodes : List Node :=
  let noChoice := following.size.eq (.n 1)
  let first := get (nth following) (.lit (.null cardT))
  let basic := both (no (explicit "异界人")) (no (explicit "异界人" 2))
  [std "友好发动" 202 requests silent (next "友好提交") (guard := basic),
   std "友好提交" 203 (writes first) (expr "G7.公开") (next "友好后段") (guard := noChoice),
   std "友好提交" 203 (writes followChosen)
     ((grantOne (msg people "跟随" x.second)).cat (expr "G7.公开")) (next "友好后段")
     (.select people followMenu) "choice" (guard := lt (.n 1) following.size)]

end Rule.Friendly
