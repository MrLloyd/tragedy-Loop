import Rules.DuskRequests

/-! 死时后续。来源与身份取自死亡批前，受益者和目标从已提交盘重新筛选。
    任意个同点来源合并一次收支。 -/
namespace Rule.Dusk
open Casting Deal Flow

def deathRole (name : String) :=
  keep "死时源" (f "deathOrigins") Death.originT ((v "死时源").second.first.eq (role name))
def origin (a : E) :=
  let input := E.cond (a.eq (card "临时工？")) (card "临时工") a
  let locations := collect "制作行" roster (.pair cardT (.opt areaT))
    ((v "制作行").first.pair (castOrigin (v "制作行")))
  let initial := lookup "查初位" locations input (.lit (.null areaT))
  get (.cond (a.eq (card "手下")) (f "henchman") initial) (area "候场")
def triggerReveals :=
  let x := v "死时揭"
  collect "死时揭" (diver.cat (deathRole "密钥")) (.pair cardT roleT) (x.first.pair x.second.first)
def keyDates (offset : E) :=
  let schedule := collect "密钥卡" (deathRole "密钥") .nat offset
  E.cond (le (f "loop") (.n 2)) schedule (.empty .seq .nat)
def tomorrow := inc (f "day")
def nextDusk := E.cond (lt (f "day") (f "days")) tomorrow (f "days")
def triggerRemoves : E :=
  let a := (v "魔术师").first
  collect "魔术师" (deathRole "魔术师") countT
    (((fromCard a).pair (token "不安")).pair (Stock.count a "不安"))
def reactive : E :=
  let x := v "源死亡"
  let r := x.second.first
  let a := v "仍活"
  let pair := fun r1 r2 => both (r.eq (role r1)) ((current a).eq (role r2))
  let love := either (pair "求爱者" "心上人") (pair "心上人" "求爱者")
  let star := both (r.eq (role "网络名流")) ((origin x.first).eq (origin a))
  let q := (Stock.request a "不安" 6 love).cat (Stock.request a "不安" 1 star)
  flat "源死亡" (f "deathOrigins") countT (flat "仍活" live countT q)

def preacherOptions : E :=
  let dead := (v "布道者").first
  let possible := unique (flat "地" (origins dead) cardT (Stock.listAt (v "地")))
  let t := v "信众"
  let opt := byJ (fields [text t]) (Stock.add t "绝" 1)
  let alternatives := collect "信众" possible (Joint.part (seqT countT)) opt
  let group := Joint.optionalEmpty alternatives (Joint.sure Stock.noCounts)
  Joint.product (seqT countT) (collect "布道者" (deathRole "布道者") (Joint.row (seqT countT)) group)
def preacherWho := Joint.audience (seqT countT) (expr "AHR.I6/选择")
def preacherArgs := Joint.menu "死亡后续" (expr "AHR.I6/选择")
def sermon := Joint.selected (seqT countT) "死亡后续" (expr "AHR.I6/选择") x
def sermonAdds := flat "布道项" sermon countT (v "布道项").second

def triggerMessages :=
  let key := flat "钥" (deathRole "密钥") msgT
    (Death.announce "揭示" (fields [text (v "钥").first,txt "密钥"]))
  let x := v "死因"
  let r := x.second.first
  let t := label x.first r
  let pairs := either (both (r.eq (role "心上人")) (anyOf "活" live ((current (v "活")).eq (role "求爱者"))))
    (both (r.eq (role "求爱者")) (anyOf "活" live ((current (v "活")).eq (role "心上人"))))
  let star := both (r.eq (role "网络名流"))
    (anyOf "活" live ((origin (v "活")).eq (origin x.first)))
  let sermon := both (r.eq (role "布道者"))
    (anyOf "域" (origins x.first) (no (empty (Stock.listAt (v "域")))))
  let tags := [(x.second.second.first,"失败"),(x.second.second.second,"槽"),
    (r.eq (role "魔术师"),"减"),(someOf [pairs,star,sermon],"加")]
  let row := tags.foldr (fun (g,k) acc => (E.cond g (fields [t k]) noTags).cat acc) noTags
  diverReveal.cat (key.cat ((backstage (flat "死因" (f "deathOrigins") textT row)).cat failMessage))

def triggerNeeded : E :=
  let xs := v "将死"
  let rows := Death.originsFor (.un (.cast .seq) xs)
  let dead := v "预死"
  let r := dead.second.first
  let a := v "生还"
  let pair (one other : String) := both (r.eq (role one)) ((current a).eq (role other))
  let star := both (r.eq (role "网络名流")) ((origin dead.first).eq (origin a))
  let reacts := anyOf "生还" live (both (no (xs.has a)) (someOf
    [star,pair "求爱者" "心上人",pair "心上人" "求爱者"]))
  .bind "将死" (expr "G3.冻结死亡").first (anyOf "预死" rows
    (someOf [dead.second.second.first,dead.second.second.second,
      (klist "身份" ["魔术师","密钥","布道者"]).has r,reacts]))

def triggerRoots : Library :=
  [pureDef "G4.死时触发" .bit triggerNeeded,
   pureDef "G4.死时全消息" (seqT msgT) triggerMessages,
   pureDef "G4.死时揭示表" (seqT (.pair cardT roleT)) ((f "revealed").cat triggerReveals),
   pureDef "LL.I6/次日限牌" (seqT .nat) ((f "keyDays").cat
     (.cond (lt (f "day") (f "days")) (keyDates tomorrow) (.empty .seq .nat))),
   pureDef "LL.I6/日末到期" (seqT .nat) ((f "keyDusk").cat (keyDates nextDusk)),
   pureDef "G4.死时增" (seqT countT) reactive,
   pureDef "MZ.I13/死时" (seqT countT) triggerRemoves,
   pureDef "AHR.I6/选择" (Joint.tableT (seqT countT)) preacherOptions]
def triggerWrites : List Write := deathWrites ++
  [⟨"tokens","G3.收支"⟩,⟨"revealed","G4.死时揭示表"⟩,
   ⟨"keyDays","LL.I6/次日限牌"⟩,⟨"keyDusk","LL.I6/日末到期"⟩]
def triggerPatch := patch triggerWrites ++ [("sermons",(deathRole "布道者").size),
  ("used",(E.one .seq Stock.nowId).cat (f "used"))]
def triggerClear : Patch := [("adds",Stock.noCounts),("removes",Stock.noCounts)]
def triggerPre (extra : E) : Patch :=
  [("removes",expr "MZ.I13/死时"),("adds",(expr "G4.死时增").cat extra)]
def triggerNodes (key : String) (point : Nat) (after : String) : List Machine.Node :=
  let follow := key ++ "再"
  let onward := fork (empty (deathRole "布道者")) after follow
  let posted := key ++ "提交"
  let back := key ++ "尾"
  let msgs := expr "G4.死时全消息"
  let automatic : Machine.Node :=
    {key,point,guard := empty preacherWho,talk := History.discussion,
     effect := ⟨triggerPatch,msgs,next back,triggerPre Stock.noCounts⟩}
  let optional : Machine.Node :=
    {key,point,guard := no (empty preacherWho),talk := History.discussion,
     offer := .select preacherWho preacherArgs, wire := "choice",
     effect := ⟨triggerPre sermonAdds,Joint.receipts sermon,next posted,[]⟩}
  let options := collect "移动选择" (Death.words ["放弃","移动"]) Round.optionT
    ((v "移动选择").pair noTags)
  [automatic,optional,std posted point triggerPatch msgs (next back),
   std back point triggerClear silent onward,
   std follow (point+1) [("sermons",sub (f "sermons") (.n 1)),
     ("world",either (f "world") (x.first.eq (txt "移动")))]
     (.one .seq (msg History.author "选择" (fields [x.first])))
     (fork (lt (.n 1) (f "sermons")) follow after) (.select History.author options) "choice"]
def triggerAccess (point : Nat) : List (Nat × List String) :=
  [(point,(triggerPatch ++ triggerClear).map Prod.fst),(point+1,["sermons","world"])]

end Rule.Dusk
