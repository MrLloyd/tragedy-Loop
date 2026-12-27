import Rules.FriendlyLayout
namespace Rule.Friendly
open Casting Deal History Flow Stock Round

def singletonArgs (xs : E) := collect "单目标" xs argsT (fields [text (v "单目标")])
def pairedArgs (xs ys : E) := flat "左值" xs argsT
  (collect "右值" ys argsT (fields [text (v "左值"),text (v "右值")]))
def neighborZones (z : E) :=
  E.cond (boards.has z)
    ((grantOne (switchAreas ["神社","医院","学校","都市"] z)).cat
      (grantOne (switchAreas ["都市","学校","医院","神社"] z))) (.empty .seq areaT)
def presentTypes (a : E) :=
  keep "有此种" tokenNames tokenT (lt (.n 0) (rawCount a (v "有此种")))
def appraisal (xs : E) : E :=
  let i := v "左序"
  let j := v "右序"
  let left := get (.bin .index xs i) (card "")
  let right := get (.bin .index xs j) (card "")
  let moves (a b : E) := collect "转筹" (presentTypes a) argsT (fields [text a,text b,text (v "转筹")])
  let options := (moves left right).cat (moves right left)
  let none := grantOne (fields [text left,text right,txt ""])
  flat "左序" (.un .range xs.size) argsT (flat "右序" (.un .range xs.size) argsT
    (.cond (lt i j) (.bind "可移" options (.cond (empty (v "可移")) none (v "可移"))) noneRows))

def otherAdults (owner xs : E) : E :=
  let a := v "成人"
  let i := v "成人序"
  let gifts := v "成人项"
  let key := a.pair (inc i)
  let ok := usable owner key (get (.bin .index gifts i) (.pair (.n 0) (.b false))).second
  flat "成人" xs argsT (.cond (charAttr a "成人")
    (.bind "成人项" (giftList a)
      (flat "成人序" (.un .range gifts.size) argsT
        (.cond ok (grantOne (fields [text a,text (inc i)])) noneRows))) noneRows)

def returnable (p : E) :=
  let z := v "已用牌"
  let ok := both ((holder z).eq p) ((zoneName z).eq (zone "已用"))
  flat "已用牌" (f "zones") argsT (.cond ok
    (grantOne (fields [text (kindOf z),text z.first.second.second])) noneRows)

def paramT := Ty.pair seatT (.pair keyT areaT)
def requestArg := v "申请"
def holderKey := requestArg.second.first
def applicant := requestArg.first
def origin := requestArg.second.second
def neighbors := v "友好同区"
def others := v "友好同区他人"
def students (xs : E) := keep "学生项" xs cardT (charAttr (v "学生项") "学生")
def high (xs : E) := keep "高不安" xs cardT (le (height (v "高不安")) (uneasy (v "高不安")))
def modes := klist "文本" ["-1","1"]
def exceptActor := allExcept live holderKey.first
def ownAbility (n : Nat) := byKey holderKey.first n

/-- K 表参数分组，键是物理卡与 1 起始能力号。仅参数相同者合行。 -/
def parameterGroups : List (List (String × Nat) × E) :=
  let each := singletonArgs
  let opt := fun t => E.cond t singleRow noneRows
  let far := (Finale.texts "同区文本" neighbors).cat (.cond (boards.has origin) (fields [text origin]) args0)
  let dates := fieldsOf "日历项" calendar .nat
  let territory := listAt (get (f "territory") (area ""))
  let allDead := flat "复查区" areas textT (corpses (v "复查区"))
  let xRules := keep "非Y" rules Constants.ruleRowT (no (isY (v "非Y")))
  [([("局外人",1),("模仿犯",1)], opt (le (.n 2) (f "loop"))),
   ([("神灵",1),("AI",1)], each dates),
   ([("神灵",2),("媒体人",2)], each far),
   ([("转校生",1),("偶像",1),("偶像",2),("异界人",1),("UP主",1)], each others),
   ([("手下",1),("职员",1),("学者",1),("小女孩",1),("幻想",2),("医生",2),("军人",2)],singleRow),
   ([("妹妹",1)],otherAdults applicant others),
   ([("大人物",1)],each (allExcept territory holderKey.first)),
   ([("从者",1),("媒体人",1)],each exceptActor),
   ([("幻想",1)],pairedArgs neighbors boards),
   ([("仙人",1)],each areas),
   ([("小女孩",2)],each (neighborZones origin)),
   ([("医生",1)],pairedArgs others modes),
   ([("刑警",1)],each (f "inLoop")),
   ([("刑警",2),("巫女",2),("军人",1),("临时工？",1)],each neighbors),
   ([("异界人",2)],each (corpses origin)),
   ([("鉴别员",1)],appraisal others),
   ([("鉴别员",2)],each allDead),
   ([("教主",1)],each (high exceptActor)),
   ([("教主",2),("护士",1)],each (high others)),
   ([("男学生",1),("女学生",1)],each (students others)),
   ([("班长",1)],returnable applicant),
   ([("情报商",1)],each (collect "选X" xRules ruleT (ruleId (v "选X")))),
   ([("上位存在",1)],pairedArgs neighbors (klist "文本" ["希","绝"])),
   ([("巫女",1)],opt (origin.eq (area "神社"))),
   ([("大小姐",1)],.cond ((klist "区域" ["学校","都市"]).has origin) (each neighbors) noneRows),
   ([("教师",1)],pairedArgs (students neighbors) modes),
   ([("教师",2)],each (students neighbors))]

def matchesGift (key : E) (rows : List (String × Nat)) :=
  someOf (rows.map fun (name,i) => hasKey key name i)

def parameters : E :=
  let other := allExcept (listAt origin) holderKey.first
  let rows := parameterGroups.foldr (fun (ks,vs) l => E.cond (matchesGift holderKey ks) vs l) noneRows
  .bind "友好同区他人" other (.bind "友好同区" ((grantOne holderKey.first).cat others) rows)

def actorOrigins (a : E) : E :=
  let base := grantOne (atArea a)
  let others := collect "附着目标"
    (keep "附卡" live cardT ((f "attached").has (fromCard (v "附卡")))) areaT
    (atArea (v "附着目标"))
  let added := E.fold "可区" "已有区" others base
    (.cond ((v "已有区").has (v "可区")) (v "已有区") ((v "已有区").cat (grantOne (v "可区"))))
  .cond (a.eq (card "UP主")) added base

def laterChoices (key z : E) : E :=
  let choices := E.cond (hasKey key "仙人") (corpses z)
    (.cond (both (hasKey key "学者") (present (f "meter"))) modes args0)
  .bind "后段域" choices (.cond (empty (v "后段域")) (fields [txt ""]) (v "后段域"))

def renderUse (u : E) :=
  act "友好" ((fields [text u.first.first,text u.first.second,text u.second.first,
    u.second.second.first]).cat u.second.second.second)
def offered : E :=
  let q := v "使用者及内调"
  let a := v "发动卡"
  let i := v "能力下标"
  let gifts := v "本卡能力"
  let g := v "本项"
  let key := a.pair (inc i)
  let z := v "视作区域"
  let available := both (usable q.first key g.second)
    (.cond (present q.second) (q.second.eq (.un .just key)) (authorized q.first key g.first))
  let u := key.pair (z.pair ((v "后段值").pair (v "实参列")))
  let terms := flat "视作区域" (actorOrigins a) choiceT
    (flat "实参列" (.call "G7.参数" (q.first.pair (key.pair z))) choiceT
      (collect "后段值" (laterChoices key z) choiceT ((renderUse u).pair u)))
  flat "发动卡" live choiceT (.bind "本卡能力" (giftList a)
    (flat "能力下标" (.un .range gifts.size) choiceT
      (.bind "本项" (get (.bin .index gifts i) (.pair (.n 0) (.b false)))
        (.cond available terms (.empty .seq choiceT)))))

def offeredRows (q : E) := E.call "G7.可声明" q
def menu (q : E) := fieldsOf "表项" (offeredRows q) optionT
def declaredUse (q label : E) := lookup "取声明" (offeredRows q) label emptyUse
def asDelegate := actorSeat.pair (.un .just ((asCard (param 0)).pair (asIndex (param 1))))

def domainRoots : Library :=
  [⟨"G7.可声明","使用者及内调",queryT,seqT choiceT,offered⟩,
   ⟨"G7.参数","申请",paramT,seqT argsT,parameters⟩,
   ⟨"G7.无视","持卡",cardT,.pair .bit (.pair .bit .bit),immunity (v "持卡")⟩]
end Rule.Friendly
