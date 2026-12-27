import Rules.DeathTrigger

/-! 阶段九入口到强制步骤尾。冻结地缚与附身、强制参数的有序积和即时后续
    均经 Machine 的预写、联合提交与出口。发狂另在 J 任意结束后的正常出口。 -/
namespace Rule.Dusk
open Casting Deal Flow

def initial : Row :=
  [("keyDusk",.many .seq .nat []),("sermons",.n 0),
   ("duskChoice",.many .seq (Joint.part amountT) []),
   ("duskBatch",.many .seq amountT []),("oldSites",.many .seq placeT [])]
def hostCards (location : E) :=
  keep "宿主卡" (fieldsOf "取卡" (f "loc") cardT) cardT
    ((fromCard (v "宿主卡")).eq location)
def oldHosts : E :=
  flat "旧附身" (f "oldSites") cardT (hostCards (v "旧附身"))
def available (location : E) :=
  keep "区域角色" live cardT ((fromArea (atArea (v "区域角色"))).eq location)
def noHost := anyOf "地缚" (f "attached") (both (allBoards.has (v "地缚"))
  (empty (available (v "地缚"))))
def curseGroups : E :=
  let location := v "原附"
  let a := v "附身选择"
  let hosts := available location
  let dest := byJ (fields [text a]) (item noTags noTargets noTags (.n 0) (.one .seq (fromCard a)))
  let req := collect "旧宿主" (hostCards location) (.opt cardT) (.un .just (v "旧宿主"))
  let keepSite := Joint.sure (item noTags req noTags (.n 0) (.one .seq location))
  let candidates := collect "附身选择" hosts (Joint.part amountT) dest
  collect "原附" (f "attached") colT (.cond (allBoards.has location)
    (Joint.optionalEmpty candidates keepSite) (.one .seq keepSite))
/-- 取下只覆盖冻结时已有宿主的坐标。库存、新附着和失去目标的地缚均保序。 -/
def removedSites : E :=
  let i := v "附着序号"
  let old := get (.bin .index (f "oldSites") i) (pos "库存")
  let stored := get (.bin .index (f "attached") i) (pos "库存")
  let host := v "原卡"
  let here := fromArea (atArea host)
  let removed := E.cond (allBoards.has here) here (pos "库存")
  collect "附着序号" (.un .range (f "attached").size) placeT
    (.fold "原卡" "保留" (hostCards old) stored removed)
def batch := f "duskBatch"
def choice := f "duskChoice"
def dueLater := keep "到时" (f "keyDusk") .nat (neg (v "到时") (f "day"))
def roots : Library :=
  [pureDef "G9.强制积" allT (Joint.product amountT factors),
   pureDef "HSA.地缚积" allT (Joint.product amountT curseGroups),
   pureDef "HSA.取下" (seqT placeT) removedSites,
   pureDef "HSA.原宿主" (seqT cardT) oldHosts,
   pureDef "G9.强制请求" Death.bagTy (requests (Joint.payloads amountT choice)),
   pureDef "G9.强制来源" (seqT .nat) (sourceIds (Joint.payloads amountT choice)),
   pureDef "G9.强制槽" (.opt .nat) (afterMeter batch),
   pureDef "G9.强制完成" (seqT Joint.strings) ((f "completed").cat (doneKeys batch)),
   pureDef "G9.强制幕后" (seqT msgT) (backstage (effects batch))] ++ triggerRoots

def choosePatch : Patch :=
  [("serial",freshBase),("sources",expr "G9.强制来源"),
   ("deathRequests",expr "G9.强制请求"),("duskBatch",Joint.payloads amountT choice)]
def pickNodes (k name : String) (point : Nat) (after : String) (clock : E)
    (extra : Patch := []) : List Machine.Node :=
  let audience := Joint.audience amountT clock
  let defaultRow := Joint.first amountT clock
  let selected := Joint.selected amountT name clock x
  [{key := k,point,guard := empty audience,talk := History.discussion,
    effect := ⟨choosePatch ++ extra,silent,next after,[("duskChoice",defaultRow)]⟩},
   {key := k,point,guard := no (empty audience),talk := History.discussion,wire := "choice",
    offer := .select audience (Joint.menu name clock),
    effect := ⟨choosePatch ++ extra,Joint.receipts choice,next after,[("duskChoice",selected)]⟩}]
def pickFields := "duskChoice" :: choosePatch.map Prod.fst
def shared := patch Death.commitWrites ++ [("used",(f "sources").cat (f "used"))]
def curseCommit : Patch := shared ++ [("attached",attached batch),("oldSites",f "attached"),
  ("noHost",noHost)]
def forceCommit : Patch := shared ++
  [("attached",(f "attached").cat (attached batch)),("meter",expr "G9.强制槽"),
   ("raises",either (f "raises") (lt (.n 0) (gain batch)))]
def commit (k : String) (point : Nat) (patches : Patch) (ms : E) (trigger after : String) : Machine.Node :=
  let anyDeath := expr "G4.死时触发"
  {key := k,point,talk := History.discussion,
   effect := ⟨patches,ms.cat (expr "G3.主死公告"),fork anyDeath trigger after,patch Death.prepareWrites⟩}
def commitFields (p : Patch) := Death.prepareWrites.map Write.field ++ p.map Prod.fst
def clear : Patch :=
  [("duskChoice",.empty .seq (Joint.part amountT)),("duskBatch",.empty .seq amountT),
   ("deathRequests",Death.empty),("sources",.empty .seq .nat),("revived",.empty .seq cardT),
   ("deathOrigins",.empty .seq Death.originT),("actualDeaths",.empty .seq cardT)]
def triggered := no (empty (f "winners"))
def stop := either triggered Stock.anyDemand
def entryMeter := E.cond (both (moduleIs "AHR") (f "world")) (up (.n 1)) (f "meter")

def nodes : List Machine.Node :=
  [std "九强制" 500 [] silent (next "九步尾") (guard := stop),
   std "九强制" 500 [] silent (fork (both (moduleIs "AHR") (f "world")) "九日槽" "九参数")
     (guard := both (no stop) (no (moduleIs "HSA"))),
   std "九日槽" 500 [("meter",entryMeter),("used",(E.one .seq freshBase).cat (f "used"))]
     silent (next "九日槽尾"),
   std "九日槽尾" 500 [] silent (next "九参数")] ++
  (pickNodes "九强制" "地缚" 501 "九附身提交" (expr "HSA.地缚积")).map
    (fun n => {n with guard := every [no stop,moduleIs "HSA",n.guard]}) ++
  [commit "九附身提交" 502 curseCommit silent "九附身死时" "九附身尾"] ++
  triggerNodes "九附身死时" 503 "九附身尾" ++
  [std "九附身尾" 505 clear silent (fork (empty (expr "HSA.原宿主")) "九前步尾" "九附身续"),
   std "九附身续" 505 [] silent (fork stop "九步尾" "九取下"),
   std "九取下" 506 [("attached",expr "HSA.取下"),("oldSites",clearPlaces)] silent (next "九前步尾"),
   std "九前步尾" 505 [] silent (next "九参数")] ++
  pickNodes "九参数" "强制" 508 "九强制提交" (expr "G9.强制积")
    [("keyDusk",dueLater),("madNight",.b false)] ++
  [commit "九强制提交" 509 forceCommit (expr "G9.强制幕后") "九强制死时" "九强制完成"] ++
  triggerNodes "九强制死时" 510 "九强制完成" ++
  [std "九强制完成" 512 (("completed",expr "G9.强制完成")::clear) silent
     (fork (empty (doneKeys batch)) "九步尾" "九完成后"),
   std "九完成后" 512 [] silent (next "九步尾")]
def access : List (Nat × List String) :=
  [(500,["meter","used"]),(501,pickFields),(502,commitFields curseCommit)] ++
  triggerAccess 503 ++
  [(505,clear.map Prod.fst),(506,["attached","oldSites"]),
   (508,"keyDusk"::"madNight"::pickFields),(509,commitFields forceCommit)] ++ triggerAccess 510 ++
  [(512,"completed"::clear.map Prod.fst)]

end Rule.Dusk
