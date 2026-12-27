import Rules.FriendlyEffects
import Rules.DeathTrigger
namespace Rule.Friendly
open Casting Deal History Flow Stock Round

def dateMark (k : E) (date : E) :=
  E.cond (both k (le (f "loop") (.n 2))) (grantOne date) (.empty .seq .nat)
def keyPatch (revealsKey : E) : Patch :=
  [("keyDays",(f "keyDays").cat
    (dateMark (both revealsKey (lt (f "day") (f "days"))) Dusk.tomorrow)),
   ("keyDusk",(f "keyDusk").cat (dateMark revealsKey Dusk.nextDusk))]
def revealedKey := both normalDisclosure (disclosedRole.eq (role "密钥"))
def ninjaMenu := collect "冒称" ninjaNames optionT (act "揭示" (fields [text (v "冒称")]))
def fakeRole := typed ninjaNames (argAt x.second 0) (role "") "所称"
def publishMenu := collect "他规" othersX optionT (act "公开X" (fields [text (v "他规")]))
def visibleMenu := menu asDelegate
def relay := declaredUse asDelegate x
def delegatePatch : Patch := [("outerUse",f "activeUse"),("activeUse",.un .just relay)]

def exIndices := E.un .range (f "attached").size
/-- F4、K2。转附只选择接收者。内部编号只用于确定一张，保留其他位置及库存。 -/
def exAtVictim :=
  keep "位号" exIndices .nat
    ((E.bin .index (f "attached") (v "位号")).eq (.un .just (fromCard victim)))
def exMove : E :=
  let target := allExcept (other victim) actor
  let labels := collect "移交人" target optionT (act "转附" (fields [text (v "移交人")]))
  (singleton "放弃").cat (.cond (empty exAtVictim) (.empty .seq optionT) labels)
def exAfter : E :=
  let q := v "旧位号"
  let same := (E.un .just q).eq (v "待转附")
  let old := get (.bin .index (f "attached") q) (pos "")
  let moved := collect "旧位号" exIndices placeT
    (.cond same (fromCard (asCard (argAt x.second 0))) old)
  .cond (x.first.eq (txt "转附")) (.bind "待转附" (nth exAtVictim) moved) (f "attached")

def shiftUp := later.eq (txt "1")
def shifted := mapMeter (.cond shiftUp (inc meter) (sub meter (.n 1)))
def returnName := E.cond (explicit "仙人") later (param 0)
def atEnd := corpses (atArea actor)
def needNew := every [explicit "仙人",no (empty atEnd),no (atEnd.has later)]
def corpseBoard (t : E) :=
  (get (nth (keep "尸行" virtualCorpses corpseT ((v "尸行").first.eq t)))
    ((txt "").pair ((area "").pair (.n 0)))).second.first
def revivePre (t : E) : Patch :=
  let virt := isVirtual t
  let grant := both (explicit "仙人") (no virt)
  stashed ++
    [("revived",.cond virt (.empty .seq cardT) (grantOne (asCard t))),
     ("removes",.cond virt (value (fromArea (corpseBoard t)) (token "密") (.n 1)) noCounts),
     ("adds",.cond grant (value (fromCard (asCard t)) (token "友") (get (ex "limit") (.n 0))) noCounts)]
def revivePatch := submitted ++ [("dead",keep "原死" (f "dead") cardT (no ((f "revived").has (v "原死"))))]

def tailRules : List (E × String) :=
  [(both (explicit "妹妹") (no (empty visibleMenu)),"妹妹内调"),(explicit "AI","七调用"),
   (ninja,"忍者替换"),
   (both (explicit "学者") (present (f "meter")),"学者调槽"),
   (explicit "仙人","友好复活"),(explicit "UP主","转附"),
   (both (explicit "情报商") (no (empty othersX)),"公开异规")]
def otherwiseDone := no (someOf (tailRules.map Prod.fst))
def useRecord := stamp.pair (actorSeat.pair active.first)
def nextUses := (f "friendUses").cat (grantOne useRecord)
def coded := fields [text actorSeat,text actor,text index]
def consume : Patch := [("friendUses",nextUses),("completed",(f "completed").cat (grantOne coded))]
def untilTail : Patch :=
  consume.map fun (k,e) => (k,E.cond otherwiseDone e (f k))
def finalBatch (name : String) (after : String) : List Node :=
  [std (name ++ "续成") 228 stashed silent (next (name ++ "续提交")),
   std (name ++ "续提交") 229 register silent (next (name ++ "续尾")),
   std (name ++ "续尾") 230 (stockClear ++ consume) silent (next after)]

def postNodes : List Node :=
  -- 「友好后段」已经通过 someOf 判定。末项即情报商，仍须有其它 X 才能进入续行。
  let branches := firstRoute tailRules.dropLast "公开异规"
  let done := next "友好续成"
  let killed := Death.death nowId victim
  let stored := stashed ++ [("deathRequests",killed)] ++ Death.prepare killed
  -- 异界人死亡及其死时都已提交，续行取新来源前撤掉上批请求。
  [std "友好后段" 204 (stockClear ++ keyPatch revealedKey ++ untilTail ++ [("deathRequests",Death.empty)]) silent
     (fork otherwiseDone "友好完成" "友好续行"),
   std "友好续行" 227 [("callTitle",.cond (explicit "AI") (dayTitle chosenDay) (f "callTitle"))]
     silent branches,
   std "妹妹内调" 205 delegatePatch (announcement actorSeat relay) (next "拒绝判定")
     (.select ownerGroup visibleMenu) "choice",
   std "忍者替换" 207 ([("revealed",revealedAfter (.b true) disclosed fakeRole)] ++
     keyPatch (fakeRole.eq (role "密钥"))) (announce disclosureName fakeRole) done
     (.select author ninjaMenu) "choice",
   std "公开异规" 208 [] (Finale.publicMsg "公开X" (fields [titleOf (argAt x.second 0)])) done
     (.select author publishMenu) "choice",
   std "转附" 209 [("attached",exAfter),
       ("followTargets",.cond (x.first.eq (txt "转附"))
         (grantOne (asCard (argAt x.second 0))) (.empty .seq cardT))]
     (choice ownerGroup x.second) done
     (.select ownerGroup exMove) "choice",
   std "学者调槽" 210 stashed silent (next "调槽提交"),
   std "调槽提交" 231 (register ++ [("meter",shifted),("raises",either (f "raises") shiftUp)]) silent
     (next "调槽尾"),
   std "调槽尾" 232 stockClear silent done,
   std "友好复活" 211 [] silent done (guard := empty atEnd),
   std "友好复活" 211 (revivePre returnName) silent (next "友好复活提交")
     (guard := both (no (empty atEnd)) (no needNew)),
   std "友好复活" 211 (revivePre (argAt x.second 0)) (choice ownerGroup x.second)
     (next "友好复活提交") (.select ownerGroup (asLabels "复活" (singletonArgs atEnd))) "choice"
     (guard := both (no (empty atEnd)) needNew),
   std "友好复活提交" 212 revivePatch silent (next "复活尾"),
   std "复活尾" 213 (stockClear ++ [("followTargets",f "revived"),("revived",.empty .seq cardT)]) silent done,
   std "友好发动" 202 (revivePre returnName) silent (next "异界复活")
     (guard := both (no (explicit "异界人")) (explicit "异界人" 2)),
   std "异界复活" 212 revivePatch silent (next "友好后段"),
   std "友好发动" 202 stored silent (next "异界提交") (guard := explicit "异界人"),
   std "异界提交" 215 (register ++ patch Death.commitWrites) (expr "G3.主死公告")
     (fork Dusk.triggerNeeded "异界死时" "友好后段")] ++
   Dusk.triggerNodes "异界死时" 216 "友好后段" ++ finalBatch "友好" "友好完成" ++
   finalBatch "妹妹外层" "妹妹外层完成"

end Rule.Friendly
