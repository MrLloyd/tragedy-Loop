import Rules.DeathChoices

/-! 第九阶段的强制请求与参数积。每个因子携带完成键、死亡项、增量、
    新附着及 J 的幕后标记。多个因子可命中同卡，提交前保留重数。 -/
namespace Rule.Dusk
open Casting Deal

def amountT := Ty.pair Joint.strings (.pair (seqT (.opt cardT))
  (.pair .nat (.pair (seqT placeT) Joint.strings)))
def colT := Joint.row amountT
def allT := Joint.tableT amountT
def noTargets := E.empty .seq (.opt cardT)
def noTags := E.empty .seq textT
def clearPlaces := E.empty .seq placeT
def hero := E.one .seq (.lit (.null cardT))
def target (a : E) := E.one .seq (.un .just a)
def totalPhysical (a : E) :=
  let x := v "实格"
  E.fold "实格" "枚数" (f "tokens") (.n 0)
    (.cond (x.first.first.eq (fromCard a)) (.bin .add (v "枚数") x.second) (v "枚数"))
def made (a : E) (k : String) := fields [txt "J",text a,txt k]
def item (key deaths tags : E) (gain : E := .n 0) (extra : E := clearPlaces) :=
  key.pair (deaths.pair (gain.pair (extra.pair tags)))
def noneHere (key : E) := item key noTargets noTags
def group := Joint.group amountT
def fixed (cond payload : E) := group cond (.one .seq (Joint.sure payload))
def byJ (args obj : E) := Joint.choice (seat "J") args obj

def origins (a : E) :=
  let others := v "附身者"
  let extra := collect "附身者" (keep "可附" live cardT
    ((f "attached").has (fromCard (v "可附")))) areaT (atArea others)
  let special := E.cond (a.eq (card "大人物"))
    (.one .seq (get (f "territory") (atArea a)))
    (.cond (a.eq (card "UP主")) extra (.empty .seq areaT))
  unique ((E.one .seq (atArea a)).cat special)
def murder (a r : E) : E :=
  let extra := every [r.eq (role "怪杰"),
    (E.bin .mod (f "day") (.n 3)).eq (.un .just (.n 0))]
  let has := either (r.eq (role "杀人狂")) extra
  let z := v "查原点"
  let occupants := keep "共处" (Stock.listAt z) cardT (neg (v "共处") a)
  let key := made a "杀人狂"
  let hit := item key (target (get (nth (v "邻人")) a)) (fields [label a r "死亡"])
  let payload := E.bind "邻人" occupants
    (.cond ((v "邻人").size.eq (.n 1)) hit (noneHere key))
  let row := E.cond (lt (.n 1) (v "原点域").size) (byJ (fields [text z]) payload) (Joint.sure payload)
  group has (.bind "原点域" (origins a)
    (collect "查原点" (v "原点域") (Joint.part amountT) row))

def poison (a r : E) : E :=
  let key := made a "强制死"
  let on := every [(klist "身份" ["魔笛手","投毒者"]).has r,le (.n 2) Stock.meter,
    no ((f "completed").has key)]
  let here := flat "毒区" (origins a) cardT (Stock.listAt (v "毒区"))
  let victims := unique ((E.one .seq a).cat here)
  let t := v "强制目标"
  let kill := byJ (fields [text t]) (item key (target t) (fields [label a r "死亡"]))
  let all := every [r.eq (role "投毒者"),le (.n 4) Stock.meter]
  (group on (collect "强制目标" victims (Joint.part amountT) kill)).cat
    (fixed all (item (made a "投毒者") hero (fields [label a r "主人公死亡"])))

def attach (a : E) : E :=
  let ok := both (a.eq (card "UP主")) ((nth (f "inLoop")).eq (.un .just (f "day")))
  let row := v "资料"
  let young := either ((charAttrs row).has (.key "属性" "少年"))
    ((charAttrs row).has (.key "属性" "少女"))
  let candidates := keep "附着对象" live cardT (anyOf "资料" (.lit Constants.characters)
    (both (row.first.eq (v "附着对象")) young))
  let t := v "少年少女"
  let key := made a "附着"
  let opt := byJ (fields [text t]) (item key noTargets noTags (.n 0) (.one .seq (fromCard t)))
  group ok (Joint.optionalEmpty (collect "少年少女" candidates (Joint.part amountT) opt)
    (Joint.sure (noneHere key)))

def zombie (a : E) := (current a).eq (role "丧尸")
def zombieTargets : E :=
  let z := v "尸区"
  let corpses := keep "尸体" (f "dead") cardT (both (zombie (v "尸体")) ((atArea (v "尸体")).eq z))
  let living := keep "活尸" (v "在区") cardT (zombie (v "活尸"))
  let real := E.bin .add corpses.size living.size
  let fake := E.cond ((f "y").eq (rule "HSA.R1")) (Stock.amount (fromArea z) "密") (.n 0)
  let majority := lt (sub (v "在区").size living.size) (.bin .add real fake)
  flat "尸区" boards cardT (.bind "在区" (Stock.listAt z)
    (.cond majority (v "在区") (.empty .seq cardT)))

def zombieGroup : E :=
  let t := v "尸选"
  let payload := item (fields [txt "J",txt "丧尸",txt "丧尸击杀"]) (target t)
    (Death.words ["丧尸/死亡"])
  .cond (moduleIs "HSA") (.bind "群目标" zombieTargets
    (group (no (empty (v "群目标")))
      (collect "尸选" (v "群目标") (Joint.part amountT) (byJ (fields [text t]) payload))))
    (.empty .seq colT)

def actors : E :=
  let a := v "强制卡"
  let r := v "强制身份"
  let temp := fixed (both (a.eq (card "临时工")) (le (.n 3) (totalPhysical a)))
    (item (made a "临时工") (target a) (fields [label a r "死亡"]))
  let witness := fixed (both (r.eq (role "目击者")) (le (.n 4) (Stock.uneasy a)))
    (item (made a "目击者") (target a) (fields [label a r "死亡",label a r "槽"]) (.n 1))
  flat "强制卡" live colT (.bind "强制身份" (current a)
    ((attach a).cat ((poison a r).cat (witness.cat (temp.cat (murder a r))))))

def factors :=
  let due := fixed (f "madNight") (item noTags hero (Death.words ["主死/主人公死亡"]))
  let keys := flat "日末日期" (f "keyDusk") colT
    (fixed ((v "日末日期").eq (f "day")) (item noTags hero (Death.words ["主死/主人公死亡"])))
  due.cat (keys.cat (zombieGroup.cat actors))

/-- 各项在日内冻结，来源号从已使用号的最大值及当前日志长度之后顺次分配。 -/
def freshBase := Stock.nowId
def sourceIds (payloads : E) :=
  collect "项序" (.un .range payloads.size) .nat (.bin .add freshBase (v "项序"))
def requests (results : E) : E :=
  let item := get (.bin .index results (v "项序")) (noneHere noTags)
  let id := E.bin .add freshBase (v "项序")
  let values := collect "受项" item.second.first Death.requestTy (id.pair (v "受项"))
  .un (.cast .bag) (flat "项序" (.un .range results.size) Death.requestTy values)
def doneKeys (results : E) :=
  let key := (v "完成项").first
  flat "完成项" results Joint.strings
    (.cond (empty key) (.empty .seq Joint.strings) (.one .seq key))
def effects (results : E) := flat "幕后项" results textT (v "幕后项").second.second.second.second
def attached (results : E) := flat "附着项" results placeT (v "附着项").second.second.second.first
def gain (results : E) :=
  E.fold "升槽项" "增量" results (.n 0)
    (.bin .add (v "增量") (v "升槽项").second.second.first)
def afterMeter (results : E) :=
  E.bind "升数" (gain results)
    (.cond (lt (.n 0) (v "升数")) (up (v "升数")) (f "meter"))

end Rule.Dusk
