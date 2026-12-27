import Rules.CastingExpr
namespace Rule.Casting

def hasValue (key : String) (test : E) := imp (present (ex key)) test
def inBounds (key maxKey : String) :=
  let n := get (ex key) (.n 0)
  hasValue key (both (le (.n 1) n) (le n (f maxKey)))

def needsAdded : E :=
  both (owns "LL.R9")
    (no (anyOf "配角" roster ((castFace (v "配角")).eq (.un .just (single (role "密钥"))))))

def conditions : List (String × E) :=
  [("b", owns "FS.R5"), ("copy", seen "模仿犯"), ("limit", seen "仙人"),
   ("day", seen "转校生"), ("loop", seen "神灵"), ("territory", seen "大人物"),
   ("y2", owns "WM.R11"), ("added", needsAdded), ("t", both (moduleIs "BTX+") (no (empty commonCards)))]

def scopeOK := every [E.has (.lit Constants.modules) (f "m"),
  (f "seats").eq (.n 4), (f "special").eq (txt "")]

def switchOK :=
  E.cond (moduleIs "LL")
    (every [no (f "dProvided"), no (present (f "d")), (f "talk").eq (.n 0)])
    (every [f "dProvided", le (get (f "d") (.n 2)) (.n 1), le (f "talk") (.n 1)])

def selectionOK : E :=
  let y := v "检查主线"
  let x := v "检查副线"
  every [(f "x").size.eq (.cond (moduleIs "FS") (.n 1) (.n 2)), distinctSeq (f "x"),
    anyOf "检查主线" rules (both (isY y) ((ruleId y).eq (f "y"))),
    allOf "副线号" (f "x") (anyOf "检查副线" rules
      (both (no (isY x)) ((ruleId x).eq (v "副线号"))))]

def amountOK := hasValue "b" (le (get (ex "b") (.n 3)) (.n 2))

def paramsOK : E :=
  let added := get (ex "added") (role "平民")
  let y2 := get (ex "y2") (f "y")
  let again := v "另主线"
  every [every (conditions.map fun (name,required) => required.eq (present (ex name))),
    amountOK, hasValue "territory" (E.has (.lit Constants.boards) (get (ex "territory") (.key "区域" ""))),
    inBounds "day" "days", inBounds "loop" "loops",
    hasValue "y2" (every [seen "情报商", neg y2 (f "y"),
      anyOf "另主线" rules (both (isY again) ((ruleId again).eq y2))]),
    hasValue "added" (both ((klist "身份" ["杀手","主谋","因果残片"]).has added) (no (supplied.has added))),
    hasValue "t" (commonCards.has (get (ex "t") (card "")))]

def cardActor (a actor : E) := E.has (.lit Constants.actorCards) (.pair actor a)
def incidentOK : E :=
  let d := v "预定"
  let e := v "事件目录"
  let a := dayActor d
  let k := dayEvent d
  let other := v "另日"
  let repeated := imp (both ((dayActor other).eq a) (neg other.first d.first))
    (both ((dayEvent other).eq k) ((klist "事件" ["MZ.E10","MC.E10"]).has k))
  let individual := both (anyOf "当事卡" names (cardActor (v "当事卡") a)) (allOf "另日" calendar repeated)
  let crowd := anyOf "群众区" (.lit Constants.actorAreas) ((v "群众区").first.eq a)
  every [lt (.n 0) d.first, le d.first (f "days"),
    anyOf "事件目录" incidents (both ((incidentId e).eq k)
      (either (k.eq (event "MZ.E3")) ((incidentTitle e).eq (dayTitle d)))),
    .cond ((klist "事件" ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"]).has k) crowd individual]

def calendarOK : E :=
  every [distinctSeq (collect "日期项" calendar .nat (v "日期项").first),
    allOf "预定" calendar incidentOK,
    imp (owns "MZ.R9") (anyOf "真自杀" calendar ((dayEvent (v "真自杀")).eq (event "MZ.E8")))]

def mask := E.un (.cast .bag)
def faceOf (a : E) := get (castFace a) common
def hasRole (a : E) (name : String) := (faceOf a).eq (single (role name))
def sourceTypes (a : E) :=
  unique (collect "来源项" (keep "槽项" (v "槽表") slotT ((v "槽项").first.eq (faceOf a)))
    (.many .bag sourceT) (v "来源项").second)

/-- 空来源仅可推定唯一选项。没有选项时，由槽袋相等拒绝多余的获配卡。 -/
def source (a : E) :=
  E.cond (empty (castSources a))
    (get (nth (sourceTypes a)) (.empty .bag sourceT)) (mask (castSources a))

def allocationOK : E :=
  let a := v "分配卡"
  let copy := get (ex "copy") (card "")
  let r := faceOf a
  let outside := every [no (present r.second),
     anyOf "对应身份" identities ((idName (v "对应身份")).eq r.first),
     no (supplied.has r.first), no (both (moduleIs "BTX+") (r.first.eq (role "因果残片")))]
  let copied := every [no (present (castFace a)), neg copy a.first, names.has copy]
  let special := E.cond (a.first.eq (card "模仿犯")) copied outside
  let normal := both (ordinary a) (neg r common)
  let checkOne := every [imp (no normal) (empty (castSources a)),
    .cond (ordinary a) (present (castFace a)) special]
  let filled := flat "分配卡" roster slotT
    (.cond normal (.one .seq (r.pair (source a))) (.empty .seq slotT))
  .bind "槽表" slots
    (both (allOf "分配卡" roster checkOne) ((mask filled).eq (mask (v "槽表"))))

def cardAttrs (a : E) : E :=
  let k := v "属性卡"
  .fold "属性卡" "属性表" (.lit Constants.characters) (.empty .seq (.key "属性"))
    (.cond (k.first.eq a) (charAttrs k) (v "属性表"))

def hasSex (a : E) (attrs : List String) :=
  anyOf "性别" (klist "属性" attrs) ((cardAttrs a.first).has (v "性别"))

/-- F2.4 在 R5 的两个槽之间逐对检验。复制槽保留来源，属性读实际获配卡。 -/
def sexOK : E :=
  let a := v "吸血鬼槽"
  let b := v "关键人物槽"
  let onSlot := fun (x : E) (r : String) =>
    both (hasRole x r) ((source x).has ((rule "HSA.R5").pair (.n 1)))
  let m := ["男性","少年"]
  let f' := ["女性","少女"]
  let opposite := either (both (hasSex a m) (hasSex b f')) (both (hasSex a f') (hasSex b m))
  imp ((f "y").eq (rule "HSA.R5"))
    (allOf "吸血鬼槽" baseCards (imp (onSlot a "吸血鬼")
      (allOf "关键人物槽" baseCards (imp (onSlot b "关键人物") opposite))))

def fixedOK : E :=
  let a := v "实际获配"
  let n := a.first
  let r := (faceOf a).first
  let tag := v "特性项"
  let printed := anyOf "特性项" identities (both ((idName tag).eq r)
    (anyOf "拒绝特性" (idTraits tag)
      ((klist "特性" ["无视友好","必定无视友好","傀儡无视友好"]).has (v "拒绝特性"))))
  let ignores := either printed (both (owns "LL.R9") (r.eq (role "密钥")))
  let actor := anyOf "当事日" calendar (cardActor n (dayActor (v "当事日")))
  let src := v "来源键"
  let girl := someOf [
    both (r.eq (role "关键人物")) (anyOf "限少女" (klist "规则" ["BTX.R1","BTX+.R1","HSA.R7"])
      (src.has (v "限少女"))),
    both ((klist "身份" ["关键人物","因果残片"]).has r) (src.has (rule "LL.R1")),
    both (r.eq (role "爱丽丝")) (src.has (rule "AHR.R9"))]
  let constraints := every [
    no (both (n.eq (card "AI")) (r.eq (role "平民"))),
    no (both (n.eq (card "妹妹")) ignores),
    imp ((klist "身份" ["强迫症","双胞胎","愚者","祭品","怪杰"]).has r) actor,
    imp (r.eq (role "侦探")) (no actor),
    imp girl ((cardAttrs n).has (.key "属性" "少女")),
    imp (both (src.has (rule "MZ.R2")) (r.eq (role "忍者"))) ((cardAttrs n).has (.key "属性" "男性"))]
  let sourceKeys := collect "来源人数" (.un (.cast .seq) (source a)) ruleT (v "来源人数").first
  imp (no (present (faceOf a).second)) (.bind "来源键" sourceKeys constraints)

def castOK : E :=
  let a := v "初区卡"
  let row := v "角色行"
  let loc := castOrigin a
  let validOrigin := E.cond (a.first.eq (card "手下")) (no (present loc))
    ((charStarts row).has (get loc (.key "区域" "")))
  let known := anyOf "角色行" (.lit Constants.characters) (both (row.first.eq a.first) validOrigin)
  .bind "槽表" slots (every [distinctSeq names, no (seen "临时工？"),
    allOf "初区卡" roster known, allOf "实际获配" baseCards fixedOK, sexOK])

end Rule.Casting
