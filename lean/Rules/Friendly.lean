import Rules.FriendlyTail
namespace Rule.Friendly
open Casting Deal History Flow Stock Round

def useRole := current actor
def still (r : String) := both (isLive actor) (useRole.eq (role r))
def marked := (f "loop").pair (actor.pair useRole)
def firstRole := no ((f "friendMarks").has marked)
def puppet := both (still "提线木偶") (le (.n 2) (variety actor))
def alice := every [still "爱丽丝",le (.n 1) meter,firstRole]
def chorus := still "童谣"
def star := both (still "网络名流") firstRole
def sorcerer := still "巫师"
def keyRole := still "密钥"
def triggers := either alice star
def moveWorld := either puppet (both (moduleIs "AHR") (giftAt active.first).second)
def friendMarks := E.cond triggers ((f "friendMarks").cat (grantOne marked)) (f "friendMarks")
def revealTrigger := either keyRole sorcerer

def finishGains : E :=
  let p := v "同伴"
  let alicePart := flat "同伴" (other actor) countT (add p "希" 1)
  let nearOrigin := keep "相同出身" (allExcept live actor) cardT
    ((Dusk.origin (v "相同出身")).eq (Dusk.origin actor))
  let starPart := flat "同伴" nearOrigin countT ((add p "友" 1).cat (add p "不安" 1))
  .cond alice alicePart (.cond star starPart noCounts)

def finishDeaths : E :=
  let victim := v "童谣目标"
  -- AHR.I12 指定集在本帧完成时取值。仙人以实到区域最终所选为准。
  let t := v "确定目标"
  let first := both (no (explicit "仙人")) ((publicTargets active).has (text t))
  let chosen := keep "确定目标" live cardT (either first ((f "followTargets").has t))
  let killed := collect "童谣目标" chosen Round.deathT (nowId.pair (.un .just victim))
  .cond puppet (Death.death nowId actor) (.cond chorus (.un (.cast .bag) killed) Death.empty)

def completeRecord : Patch :=
  [("friendMarks",friendMarks),("world",either (f "world") moveWorld),
   ("revealed",revealedAfter revealTrigger actor useRole)] ++ keyPatch keyRole
def completePatch : Patch :=
  let killed := expr "G7.完成死亡"
  completeRecord ++ [("deathRequests",killed),("adds",expr "G7.完成增加"),("removes",noCounts)] ++
    stashed ++ Death.prepare killed
def completionMessage := E.cond revealTrigger (announce (text actor) useRole) silent
def wantsRise := x.first.eq (txt "加槽")
def wizardMenu := (singleton "放弃").cat (singleton "加槽")
def effectiveWizard := (singleton "放弃").cat
  (.cond (retryAllowed (.lit (.null candidateT)) (.b true) active (.empty .seq retryTableT))
    (singleton "加槽") (.empty .seq optionT))
def risePatch : Patch := register ++ [("raises",.b true),("meter",increaseMeter)]
def endPatch : Patch :=
  stockClear ++ [("activeUse",f "outerUse"),("outerUse",absentUse),("revived",.empty .seq cardT),
    ("followTargets",.empty .seq cardT),("deathRequests",Death.empty),
    ("deathOrigins",.empty .seq Death.originT),("actualDeaths",.empty .seq cardT)]
def resumeOuter := every [innerUse,no Stock.anyDemand,empty (f "winners")]
def finishReturn (name : String) : List (E × Machine.Exit) :=
  if name == "友好" then fork resumeOuter "妹妹外层续成" "任意步尾" else next "任意步尾"
def riseOrReturn : Patch :=
  [("serial",.cond wantsRise nowId (f "serial")),
   ("sources",.cond wantsRise (grantOne nowId) (.empty .seq .nat))] ++
  ((endPatch.filter fun r => r.1 != "sources").map fun (k,e) =>
    (k,if k == "deathRequests" then e else E.cond wantsRise (f k) e))
def finishAt (contextName : String) : List Node :=
  let done := contextName ++ "返回"
  let die := contextName ++ "触发死亡"
  let gain := contextName ++ "触发增加"
  let wizard := contextName ++ "巫师升槽"
  let wizardBatch := contextName ++ "巫师提交"
  let react := contextName ++ "死时"
  let dying := either puppet chorus
  -- 末段结束仍揭示巫师，只在轮回可继续时开放可选升槽。
  let extra := someOf [dying,triggers,every [sorcerer,no Stock.anyDemand,empty (f "winners")]]
  let after := finishReturn contextName
  [std (contextName ++ "完成") 218 completePatch completionMessage
     (firstRoute [(dying,die),(triggers,gain)] wizard) (guard := extra),
   std (contextName ++ "完成") 218 (completeRecord ++ endPatch) completionMessage after (guard := no extra),
   std wizard 219 riseOrReturn (choice (grantOne leader) (fields [x.first]))
     (firstRoute ([(wantsRise,wizardBatch)] ++
       (if contextName == "友好" then [(resumeOuter,"妹妹外层续成")] else [])) "任意步尾")
     (.select (grantOne leader) wizardMenu) "choice",
   std wizardBatch 233 risePatch silent (next done),
   std gain 220 submitted silent (next done),
   std die 221 (register ++ patch Death.commitWrites)
     (expr "G3.主死公告") (fork Dusk.triggerNeeded react done)] ++ Dusk.triggerNodes react 222 done

def completionNodes : List Node :=
  finishAt "友好" ++ finishAt "妹妹外层" ++
  [std "友好返回" 224 endPatch silent (finishReturn "友好"),
   std "妹妹外层返回" 224 endPatch silent (next "任意步尾")]

def treeKey := (f "loop").pair (f "day")
def treeMenu : E :=
  let a := card "御神木"
  let t := v "受让"
  let k := v "树上筹"
  -- K2 御神木。无视只在第五阶段追加剧作家的强制义务，主人公的次数独立。
  let available := every [isLive a,no ((f "friendTree").has treeKey)]
  let option := act "能力" (fields [txt "御神木",txt "移交",txt "",txt "御神木",text t,text k])
  .cond available (flat "受让" (other a) optionT
    (collect "树上筹" (presentTypes a) optionT option)) (.empty .seq optionT)
def treePatch : Patch :=
  let k := argAt x.second 5
  let t := asCard (argAt x.second 4)
  stashed ++ [("adds",tokenMove t k),("removes",tokenMove (card "御神木") k),
    ("friendTree",(f "friendTree").cat (grantOne treeKey))]

def sixMenu := endOption.cat (treeMenu.cat (menu (regular leader)))
def sixEffective := endOption.cat (treeMenu.cat (.call "G7.有效友好" (regular leader)))
def sixUse := declaredUse (regular leader) x
def isEnd := x.first.eq (txt "结束")
def isTree := x.first.eq (txt "能力")
def isDeclaration := x.first.eq (txt "友好")
def retainTree (k : String) (e : E) := (k,E.cond isTree e (f k))
/-- MC.E11 结束的是效果所在的阶段。AI 调用返回后依然允许继续使用友好；
    只有实际选择结束第六阶段时，才兑现本阶段的轮末要求。 -/
def sixPhase := E.cond isEnd (.cond (f "eventEnd") (txt "轮末") (txt "7")) (f "phase")
def sixExits : List (E × Machine.Exit) :=
  [(both isEnd (f "eventEnd"),jump "轮末"),(both isEnd (no (f "eventEnd")),jump "七事件"),
   (both (no isEnd) isTree,jump "御神木提交"),(both (no isEnd) (both (no isTree) (.b true)),jump "拒绝判定")]
def sixPatch : Patch :=
  [("phase",sixPhase),
   ("demands",.cond (both isEnd (f "eventEnd"))
     ((grantOne (txt "立即结束")).cat (f "demands")) (f "demands")),
   ("eventEnd",.cond isEnd (.b false) (f "eventEnd")),
   ("activeUse",.cond isDeclaration (.un .just sixUse) absentUse)] ++
    treePatch.map (fun (k,e) => retainTree k e)
def sixMessage := E.cond isEnd (endMsg ownerGroup)
  (.cond isTree (choice ownerGroup x.second) (announcement leader sixUse))
def firstNodes : List Node :=
  [std "六友好" 200 sixPatch sixMessage sixExits
    (.select ownerGroup (expr "G7.第六阶段")) "choice",
   std "御神木提交" 225 submitted silent (next "御神木尾"),
   std "御神木尾" 226 stockClear silent (next "任意步尾")]

def library : Library :=
  [pureDef "G7.第六阶段" (seqT optionT) sixMenu,
   pureDef "G7.有效第六阶段" (seqT optionT) sixEffective,
   pureDef "G7.有效巫师" (seqT optionT) effectiveWizard,
   pureDef "G7.完成死亡" Death.bagTy finishDeaths,
   pureDef "G7.完成增加" submitT finishGains] ++
  actionRoots ++ declarationRoots ++ domainRoots
def nodes := firstNodes ++ responseNodes ++ actionNodes ++ postNodes ++ completionNodes
def access : List (Nat × List String) :=
  let fields := fun (p : Patch) => p.map Prod.fst
  let killFields := "used" :: Death.commitWrites.map Write.field
  [(200,fields sixPatch),(201,fields (acceptPatch declined)),
   (202,fields (requests ++ revivePre returnName) ++ ["deathRequests","frozenDeath"]),
   (203,fields (writes (.lit (.null cardT)))),(204,fields stockClear ++ ["keyDays","keyDusk","deathRequests"]),
   (205,fields delegatePatch),(207,["revealed","keyDays","keyDusk"]),
   (208,[]),(209,["attached","followTargets"]),(210,fields stashed),(211,fields (revivePre later)),
   (212,fields revivePatch),(213,"followTargets" :: "revived" :: fields stockClear),
   (215,killFields)] ++
  Dusk.triggerAccess 216 ++
  [(218,fields (completePatch ++ endPatch)),(219,fields riseOrReturn),(220,fields submitted),(221,killFields)] ++
  Dusk.triggerAccess 222 ++ [(224,fields endPatch),(225,fields submitted),(226,fields stockClear),
    (227,["callTitle"]),(228,fields stashed),(229,fields register),(230,fields stockClear),
    (231,["used","meter","raises"]),(232,fields stockClear),(233,fields risePatch)]

end Rule.Friendly
