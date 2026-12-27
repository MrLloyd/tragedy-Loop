import Rules.Forced
import Rules.FriendlyDeclaration
import Rules.DuskFlow
namespace Rule.Round
open Casting Deal History Flow Stock

def eligibilityData :=
  let a := v "决战实体"
  collect "决战实体" entities Finale.recordT ((current a).pair (count a "希"))
def winning (letter : String) (threshold : Nat) (marks : String) :=
  let r := v "验席"
  let owners := fieldsOf "胜者" (keep "验席" Finale.indexed (.pair seatT .nat)
    (both ((Finale.letterOf r).eq (txt letter)) ((expr "LL.当前背叛").has r.first))) seatT
  E.cond (both (empty (f "winners")) (le (.n threshold) (f marks).size)) owners (f "winners")
def lockAt (which : E) :=
  E.cond (which.eq (txt "6")) (winning "B" 6 "沟通")
    (.cond (which.eq (txt "9")) (winning "A" 5 "死亡") (f "winners"))
def locks : Library :=
  [⟨"LL.验锁","阶段名",textT,seqT seatT,lockAt (v "阶段名")⟩,
   pureDef "LL.当前背叛" Finale.ownersT (Finale.excludedAt eligibilityData)]
def stepTail (k : String) (p : Nat) (proceed : List (E × Machine.Exit)) : Node :=
  let win := E.call "LL.验锁" (f "phase")
  let stay := both (empty win) (no anyDemand)
  let rest := proceed.map fun (g,d) => (both stay g,d)
  {key := k,point := p,talk := discussion,
   effect := ⟨[("phase",.cond (empty win) (.cond anyDemand (txt "轮末") (f "phase")) (txt "终局")),
     ("winners",win)],Finale.finishMsg win,
     [(no (empty win),.endGame win),(both (empty win) anyDemand,jump "轮末")] ++ rest,
     [("finaleRecords",eligibilityData)]⟩}

def tailNames := ["phase","winners","finaleRecords"]
def dailyTails : List Node :=
  [stepTail "七步尾" 58 (next "事件尾"),stepTail "五步尾" 36 (next "五任意"),stepTail "六步尾" 40 (next "六友好"),
   stepTail "事件步尾" 44 (next "进入交替"),stepTail "九步尾" 47 (next "九任意"),
   stepTail "任意步尾" 48 [(five,jump "五任意"),((f "phase").eq (txt "6"),jump "六友好"),
     ((f "phase").eq (txt "9"),jump "九任意")],
   stepTail "日末步尾" 49 (next "换日")]

def lastCheck := expr "G9.日末主死"
def dayOver := no (empty lastCheck)
def nextDay := expr "G5.下一日"
def dayLimit (which : String) (t : Ty) (test : E) :=
  let relevant := keep "期限" (f which) (.pair .nat t) test
  unique (collect "届期" relevant t (v "届期").second)
def laterBlocks := dayLimit "blockExpiry" areaT (le nextDay (v "期限").first)
def laterLocks := dayLimit "moveLocks" cardT (nextDay.eq (v "期限").first)
def dailyReset : Patch :=
  [("day",nextDay),phase "1",("blocked",laterBlocks),("locked",laterLocks),
   ("origins",noMoves),
   ("hermit",.b false),("world",.b false),("noHost",.b false)]
def completedDays : Patch :=
  [phase "轮末",("demands",(grantOne (txt "最终日完")).cat (f "demands"))]
def shift : List Node :=
  [std "进入交替" 45 [phase "8"] silent (next "交替"),
   {key := "交替",point := 46,talk := discussion,
    effect := ⟨[phase "9",("leader",expr "G5.交替"),("winners",.call "LL.验锁" (txt "9"))],silent,
      fork (empty (.call "LL.验锁" (txt "9"))) "九强制" "九步尾",[("finaleRecords",eligibilityData)]⟩},
   std "换日" 50 dailyReset silent (next "登场") (guard := no lastDay),
   std "换日" 50 completedDays silent (next "轮末") (guard := lastDay)]
def extraFailure := every [anyOf "猎犬" (f "hounds") (lt (v "猎犬") (f "day")),
    (f "inLoop").has (f "day")]
def eventStage : Patch :=
  [("serial",nowId),("sources",grantOne nowId),("eventEnd",.b false),
   ("demands",.cond (f "eventEnd") ((grantOne (txt "立即结束")).cat (f "demands")) (f "demands")),
   ("deathRequests",.cond extraFailure (Death.loss nowId) Death.empty)]
def heroCommit (k : String) (p : Nat) (tail : String) : Node :=
  {key := k, point := p, talk := discussion,
   effect := ⟨register ++ patch Death.commitWrites,expr "G3.主死公告",next tail,patch Death.prepareWrites⟩}
def heroClear := stockClear ++ [("deathRequests",Death.empty)]
def eventTail : List Node :=
  [std "事件尾" 41 eventStage silent (next "事件尾提交"),heroCommit "事件尾提交" 42 "事件尾完成",
   std "事件尾完成" 43 heroClear silent (next "事件步尾"),
   heroCommit "日末提交" 51 "日末完成",
   std "日末完成" 52 (heroClear ++ [("completed",(f "completed").cat
      (grantOne (fields [txt "J",txt "WM",txt "WM"])))]) silent (next "日末完成后"),
   std "日末完成后" 52 [] silent (next "日末步尾")]

def fiveWrites := guarded isAct actPrep ++ guarded isFriend Friendly.fivePatch ++
  [("phase",.cond isEnd (txt "6") (f "phase")),
   ("winners",.cond isEnd (.call "LL.验锁" (txt "6")) (f "winners"))]
def nineWrites := guarded isAct (actPrep.filter fun w => !["serial","sources","deathRequests"].contains w.1) ++
  [("serial",.cond (either isAct dayOver) nowId (f "serial")),
   ("sources",.cond (either isAct dayOver) (grantOne nowId) (f "sources")),
   ("deathRequests",.cond isAct (E.call "G12.声明" x).second.second.second.second.second.first
     (.cond dayOver (Death.loss nowId) Death.empty)),
   ("keyDusk",.cond isEnd Dusk.dueLater (f "keyDusk"))]
def optional : List Node :=
  [{key := "五任意", point := 53,talk := discussion,wire := "choice",
    offer := .select author (endOption.cat (actMenu.cat Friendly.fiveMenu)),
    effect := ⟨fiveWrites,.cond isEnd (endMsg author) (.cond isFriend Friendly.fiveMessage privateArgs),
      [(isAct,jump "任意提交"),(isFriend,Friendly.fiveJump),(both isEnd (empty (.call "LL.验锁" (txt "6"))),jump "六强制"),
       (both isEnd (no (empty (.call "LL.验锁" (txt "6")))),jump "六步尾")],
      [("finaleRecords",eligibilityData)]⟩},
   std "九任意" 54 nineWrites (.cond isEnd (endMsg author) privateArgs)
     [(isAct,jump "任意提交"),(both isEnd dayOver,jump "日末提交"),(both isEnd (no dayOver),jump "换日")]
     (.select author (endOption.cat actMenu)) "choice"]
def heroAccess := ["used","frozenDeath"] ++ Death.commitWrites.map Write.field
def passageBudget : List (Nat × List String) :=
  [36,40,44,47,48,49,58].map (fun n => (n,tailNames)) ++
  [(41,eventStage.map Prod.fst),(42,heroAccess),(43,heroClear.map Prod.fst),
   (45,["phase"]),(46,["leader","phase","winners","finaleRecords"]),
   (50,((completedDays ++ dailyReset).map Prod.fst).eraseDups),(51,heroAccess),(52,"completed"::heroClear.map Prod.fst),
   (53,"finaleRecords"::fiveWrites.map Prod.fst),(54,nineWrites.map Prod.fst)]
end Rule.Round

