import Rules.EventChoice
import Rules.Placement

namespace Rule.Event
open Casting Deal

def any (i : Nat) := anyOf "效果分量" batch (col i (v "效果分量"))
def totalGain := E.fold "增槽" "实增" batch (.n 0) (plus (v "实增") (col 8 (v "增槽")))
def revealList := projectAll batch 4 (.pair cardT roleT)
def keys := keep "揭示" revealList (.pair cardT roleT)
  (both ((v "揭示").second.eq (role "密钥")) (le (f "loop") (.n 2)))
def blocks := projectAll batch 6 areaT
def expiry :=
  let last := plus (f "day") (.n 2)
  collect "新封锁" blocks (.pair .nat areaT)
    ((E.cond (lt (f "days") last) (f "days") last).pair (v "新封锁"))
def limits := collect "新禁移" (projectAll batch 7 cardT) (.pair .nat cardT)
  (Dusk.tomorrow.pair (v "新禁移"))
def spent :=
  let gs := E.un (.cast .seq) (expr "G3.冻结死亡").second.first
  collect "耗护" gs countT (((fromCard (v "耗护")).pair (token "护")).pair (.n 1))
def submitPre : Flow.Patch := Flow.patch Death.prepareWrites ++ [("removes",(f "removes").cat spent)]
def follow := E.call "G2.跟随" (f "moves")
def tag (x : E) := fields [text (get x cardElse)]
def followMenu := collect "跟随卡" follow Round.optionT ((txt "跟随").pair (tag (v "跟随卡")))
def chosen := head (keep "跟随者" follow (.opt cardT) ((tag (v "跟随者")).eq Flow.x.second)) noCard
def newLoc (followed : E) := E.call "G2.移位" ((f "moves").pair followed)
def changed (followed : E) :=
  let m := v "移动项"
  let dest := lookup "实际位置" (newLoc followed) m.first nowhere
  fieldsOf "实移项" (keep "移动项" (f "moves") locT (neg dest (atArea m.first))) cardT
def freshExposure (due : E) := collect "揭钥" keys .nat due
def commitPatch (followed : E) : Flow.Patch :=
  Flow.patch (Death.commitWrites.filter (·.field != "tokens")) ++
  [Round.closeMovement,("tokens",expr "G3.收支"),("loc",newLoc followed),("eventMoved",changed followed),
   ("used",(f "sources").cat (f "used")),("revealed",(f "revealed").cat revealList),
   ("keyDays",.cond (lt (f "day") (f "days")) ((f "keyDays").cat (freshExposure Dusk.tomorrow))
     (f "keyDays")),("keyDusk",(f "keyDusk").cat (freshExposure Dusk.nextDusk)),
   ("attached",(f "attached").cat (projectAll batch 5 placeT)),
   ("blocked",unique ((f "blocked").cat blocks)),("blockExpiry",(f "blockExpiry").cat expiry),
   ("moveLocks",(f "moveLocks").cat limits),
   ("meter",.cond (lt (.n 0) totalGain) (Dusk.up totalGain) (f "meter")),
   ("raises",either (f "raises") (lt (.n 0) totalGain)),
   ("eventEnd",either (f "eventEnd") (any 9)),("madNight",either (f "madNight") (any 10)),
   ("hounds",.cond (any 11) ((f "hounds").cat (one (f "day"))) (f "hounds")),
   ("world",either (f "world") (any 12)),("dueGrant",either (f "dueGrant") (any 13)),
   ("banAttachment",either (f "banAttachment") (any 14))]
def commitMessages :=
  (flat "公告" batch msgT (afterCols 18 (v "公告"))).cat (expr "G3.主死公告")
def commitExits (i : Nat) := Flow.fork (expr "G4.死时触发")
  (address "七死时" i) (address "七返回" i)
def automatic := head follow noCard
def commits (i : Nat) : List Machine.Node :=
  [{key := address "七提交" i,point := 311,talk := History.discussion,guard := follow.size.eq (.n 1),
    effect := ⟨commitPatch automatic,commitMessages,commitExits i,submitPre⟩},
   {key := address "七提交" i,point := 311,talk := History.discussion,guard := lt (.n 1) follow.size,
    offer := .select History.people followMenu,wire := "choice",
    effect := ⟨commitPatch chosen,commitMessages.cat (one (msg History.people "跟随" Flow.x.second)),
       commitExits i,submitPre⟩}] ++ Dusk.triggerNodes (address "七死时" i) 312 (address "七返回" i)

def stop := either Stock.anyDemand (no (empty (f "winners")))
def more := no (empty (f "tailSegments"))
def resume := both (no stop) more
def clear : Flow.Patch :=
  [("eventSelected",.empty .seq partT),("eventBatch",.empty .seq impactT),
   ("moves",noLoc),("adds",Stock.noCounts),("removes",Stock.noCounts),
   ("deathRequests",Death.empty),("deathOrigins",.empty .seq Death.originT),("actualDeaths",noItems),
   ("sources",.empty .seq .nat),("virtual",.cond resume (virtual (f "eventVirtual")) noLoc),
   ("tailSegments",noTexts)]
def closed := E.call Dusk.tail.key (no (empty (f "winners")))
def done := closed.eq (txt "完成")
def tailPatch : Flow.Patch := clear ++
  [("completed",.cond called (f "completed") (.call "G8.完成登记" (no (empty (f "winners")))))]
def fool := both (moduleIs "MC") (no (empty Dusk.fools))
def foolRemove := collect "愚者" Dusk.fools countT
  (((fromCard (v "愚者")).pair (token "不安")).pair (Stock.count (v "愚者") "不安"))
def foolPrivate := Dusk.backstage (collect "愚者" Dusk.fools textT
  (Dusk.label (v "愚者") (role "愚者") "减"))

/-- χ 检查每次提交后的实际公开投影，包含中途改动又复原的情况。
    发生入口结束时为基点，排除 MC 的发生增量。 -/
def changedSince (k : String) (kind : Kind) (sequence : Bool) :=
  let xs := E.field .past k
  let first := atIndex (v "列") (f "eventStart") (f k)
  let later := atIndex (v "列") (v "之后") (f k)
  let compare := if sequence then neg (.un (.cast kind) later) (.un (.cast kind) first) else neg later first
  E.bind "列" xs (anyOf "之后" (.un .range (v "列").size)
    (both (lt (f "eventStart") (v "之后")) compare))
def difference :=
  let sorted := ["loc","dead","tokens","blocked","死亡","沟通","demands","zones"]
  someOf ((sorted.map (fun k => changedSince k .set true)) ++
    [changedSince "attached" .bag true,changedSince "meter" .seq false])
def maximum (ns : List Nat) := ns.foldl max 0
def directMax := maximum (catalogue.map (·.2.2))
def calleeMax := maximum ((catalogue.filter (fun r => callTargets.contains r.1)).map (·.2.2))
/-- 教主取两遍，其余至多一遍。嵌套调用只可能是一个选参段后接一个无调用列。
    最后一层未清余段时无合法出口，不伪造完成，不截断。 -/
def stageCount := 2 * max directMax (1 + calleeMax)
def returning (i : Nat) : Machine.Node :=
  Flow.std (address "七返回" i) 314 tailPatch Flow.silent
    [(more,Flow.jump (address "七续" i)),(both (no more) called,Flow.jump "友好续成"),
     (every [no more,no called,done],Flow.jump "七完成后"),
     (every [no more,no called,no done],Flow.jump "七现象")]
def continuing (i : Nat) : Machine.Node :=
  let proceed := if i+1 < stageCount then [(no stop,Flow.jump (address "七段" (i+1)))] else []
  Flow.std (address "七续" i) 314 [] Flow.silent
    (proceed ++ [(both stop called,Flow.jump "友好返回"),(both stop (no called),Flow.jump "七现象")])
def closing : List Machine.Node :=
  [Flow.std "七完成后" 316 [("removes",foolRemove)] Flow.silent
     (Flow.fork fool "七愚者" "七现象"),
   Flow.std "七愚者" 317 [("tokens",expr "G3.收支"),("used",(one Stock.nowId).cat (f "used"))]
     foolPrivate (Flow.next "七愚者尾"),
   Flow.std "七愚者尾" 318 [("removes",Stock.noCounts)] Flow.silent (Flow.next "七现象"),
   Flow.std "七现象" 315 []
     (.call Death.phenomenon.key (((f "completed").has Dusk.mark).pair
       ((expr "G8.变化").pair (f "eventTitle"))))
     (Flow.next "七步尾")]
def steps := (List.range stageCount).flatMap fun i => choosing i ++ commits i ++ [returning i,continuing i]
def nodes := opening ++ steps ++ closing
def library := [pureDef "G8.变化" .bit difference,table,advancing,advanceOne] ++ definitions
def access := openAccess ++ choosingAccess ++
  [(311,(submitPre ++ commitPatch automatic).map Prod.fst)] ++ Dusk.triggerAccess 312 ++
  [(314,tailPatch.map Prod.fst),(315,[]),(316,["removes"]),(317,["tokens","used"]),(318,["removes"])]

end Rule.Event
