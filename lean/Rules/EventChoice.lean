import Rules.EventEffects

namespace Rule.Event
open Casting Deal

def projectAll (xs : E) (k : Nat) (t : Ty) :=
  flat "并项" xs t (col k (v "并项"))
def allMoves (xs : E) := projectAll xs 2 locT
def chosenItems := Joint.payloads impactT frozen
def allDeaths (xs : E) :=
  E.fold "并死" "死袋" xs Death.empty ((v "死袋").cat (col 3 (v "并死")))
def tracksIndex := E.un .range tracks.size
def table : Formula :=
  let groups := collect "段号" tracksIndex rowT (.call atStage.key (v "段号"))
  let together := Joint.product impactT groups
  let chosen := Joint.payloads impactT (v "组合")
  pureDef "G8.组合" tableT (keep "组合" together rowT (.call "G2.相容" (allMoves chosen)))
def all := expr table.key
def seatsHere := Joint.audience impactT all
def menu := Joint.menu "事件参数" all
def selectedItems := Joint.selected impactT "事件参数" all Flow.x

def fieldSeries (i : Nat) (t : Ty) := collect "留存" chosenItems t (col i (v "留存"))
def callRow (pair : String × String) := V.pair (.key "事件" pair.1) (.just (.key "事件" pair.2))
def invocation :=
  let key := (head (v "轨").first (missing.pair (.n 0))).first
  let links := E.lit (.many .seq (.pair eventT (.opt eventT)) (calls.map callRow))
  links.has (key.pair (v "轨").second)
def advanceOne : Formula :=
  let chosen := (v "轨").second
  let extra := E.cond invocation (plan (get chosen missing)) noPlan
  let pending := withoutHead (v "轨").first stageT (missing.pair (.n 0))
  ⟨"G8.单轨","轨",.pair planT (.opt eventT),planT,extra.cat pending⟩
def advancing : Formula :=
  let chosen := col 15 (atIndex (v "各项") slot (Impact.data {}))
  let result := E.call advanceOne.key (track.pair chosen)
  ⟨"G8.余段","各项",seqT impactT,stagesT,collect "当事序" tracksIndex planT result⟩
def queue := E.call advancing.key chosenItems
def tailRecord := collect "非空段" (keep "余轨" queue planT (no (empty (v "余轨"))))
  textT (text (v "非空段").size)
def ids := collect "来源序" tracksIndex .nat (plus Stock.nowId (v "来源序"))
/-- AI 调用时，AHR.E1、5、8、9、11 的逐段显式人选（含 E7 插入段）
    由 previous 列给出。区域全体、当事人自身和纯版图选择不增添人选。 -/
def calledTargets : E :=
  let a := v "所指"
  let marked := flat "所指" (fieldSeries 16 (.opt cardT)) cardT
    (.cond (present a) (one (get a cardElse)) noItems)
  .cond (both called (moduleIs "AHR")) (unique ((f "followTargets").cat marked)) (f "followTargets")
def prep : Flow.Patch :=
  [("eventBatch",chosenItems),("eventTracks",queue),("tailSegments",tailRecord),
   ("eventPrev",fieldSeries 16 (.opt cardT)),("eventAgents",fieldSeries 17 (.opt seatT)),
   ("eventOld",f "loc"),("adds",projectAll chosenItems 0 countT),
   ("removes",projectAll chosenItems 1 countT),("moves",allMoves chosenItems),
   ("deathRequests",allDeaths chosenItems),("sources",ids),("serial",source),
   ("followTargets",calledTargets),("settledLoc",settledPositions (allMoves chosenItems) false)]
def saved (xs : E) : Flow.Patch := [("eventSelected",xs)]

/-- 孤守同地时先按卡合并坐标，恢复参数时仍向两位当事人分别发消息和请求。 -/
def othersByActor := collect "当事序" tracksIndex (seqT cardT) other
def unionMembers :=
  let group := v "分量"
  let notYet := keep "候选" group cardT (no ((v "名单").has (v "候选")))
  E.fold "分量" "名单" othersByActor noItems ((v "名单").cat notYet)
def sharedZone :=
  let a := head actors cardElse
  allOf "检查卡" actors ((currentZone (v "检查卡")).eq (currentZone a))
def isolated :=
  let first := head (head tracks noPlan) (missing.pair (.n 0))
  every [first.first.eq (event "HSA.E4"),sharedZone,no (empty unionMembers)]
def isolationOffer :=
  Machine.Offer.words (one owner) unionMembers.size (destinations (currentZone (head actors cardElse)))
def isolationChoice :=
  let z := v "已选路径"
  let who := v "他人"
  let d := lookup "合并命令" z who nowhere
  let people := v "各自"
  let path := collect "他人" people areaT d
  let labels := collect "路线标签" path textT (text (v "路线标签"))
  let component := selected labels {moves := routes people path}
  E.bind "已选路径" (routes unionMembers Flow.x)
    (collect "各自" othersByActor partT (.cond (empty people) idle component))
def commonOffer := Machine.Offer.select seatsHere menu
def address (k : String) (i : Nat) := if i = 0 then k else k ++ "/" ++ toString (i+1)
def choosing (i : Nat) : List Machine.Node :=
  let exits := Flow.next (address "七提交" i)
  let receipt := Joint.receipts frozen
  [{key := address "七段" i,point := 310,talk := History.discussion,
    guard := both (no isolated) (empty seatsHere),
    effect := ⟨prep,Flow.silent,exits,saved (Joint.first impactT all)⟩},
   {key := address "七段" i,point := 310,talk := History.discussion,
    guard := both (no isolated) (no (empty seatsHere)),offer := commonOffer,wire := "choice",
    effect := ⟨prep,receipt,exits,saved selectedItems⟩},
   {key := address "七段" i,point := 310,talk := History.discussion,
    guard := isolated,offer := isolationOffer,wire := "isolate",
    effect := ⟨prep,receipt,exits,saved isolationChoice⟩}]
def choosingAccess := [(310,"eventSelected"::prep.map Prod.fst)]

end Rule.Event
