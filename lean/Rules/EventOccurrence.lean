import Rules.EventLayout

namespace Rule.Event
open Casting Deal

def dayEmpty := (E.n 0).pair ((txt "").pair ((txt "").pair
    (missing.pair ((E.key "当事人" "").pair (txt "")))))
def today := head Stock.eventAt dayEmpty
def actual := dayEvent today
def publicName := dayTitle today
def named := dayActor today
def roleIs (a : E) (s : String) := (current a).eq (role s)
def byCard := lookup "当事卡名" (.lit Constants.actorCards) named cardElse
def byZone := lookup "当事区名" (.lit Constants.actorAreas) named nowhere
def findTitle (id : E) :=
  let rows := collect "事件表" incidents (.pair eventT textT)
    ((incidentId (v "事件表")).pair (incidentTitle (v "事件表")))
  lookup "事件名" rows id (txt "")
def calledKey :=
  let rows := collect "公开名表" incidents (.pair textT eventT)
    ((incidentTitle (v "公开名表")).pair (incidentId (v "公开名表")))
  lookup "公开名" rows (f "callTitle") missing
def crowd (id : E) := test id ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"]
def corpses (z : E) :=
  let bodies := keep "实尸" (f "dead") cardT ((atArea (v "实尸")).eq z)
  plus bodies.size (Stock.amount (fromArea z) "密")
def minimum := E.cond (actual.eq (event "HSA.E7")) (.n 0)
  (.cond (actual.eq (event "HSA.E9")) (.n 1) (.n 2))
def meeting := both (crowd actual) (le minimum (corpses byZone))
def multiple := E.cond (byCard.eq (card "临时工")) (klist "卡" ["临时工","临时工？"]) (one byCard)
def detectiveChoice := every [(f "meter").eq (.un .just (.n 0)),live.has (card "大人物"),
  roleIs (card "大人物") "侦探"]

def threshold (a : E) :=
  let row := v "角色表"
  let limit := E.fold "角色表" "限" (.lit Constants.characters) (.n 0)
    (.cond (row.first.eq a) (get (charLimit row) (.n 0)) (v "限"))
  E.cond (a.eq (card "仙人")) (get (ex "limit") (.n 0)) limit
def forbidden (a : E) :=
  either ((f "eventBan").has a) (anyOf "邻座" (Stock.other a) (roleIs (v "邻座") "预言家"))
def forced (a detective : E) :=
  let b := v "侦探候选"
  let z := atArea a
  let here := E.cond (b.eq (card "大人物")) detective (atArea b)
  let detect := both ((f "meter").eq (.un .just (.n 0)))
    (anyOf "侦探候选" live (both (roleIs b "侦探") (here.eq z)))
  let watcher := both (lt (.n 0) (Stock.count a "绝"))
    (anyOf "监视卡" (Stock.listAt z) (roleIs (v "监视卡") "监视者"))
  someOf [roleIs a "强迫症",actual.eq (event "AHR.E6"),detect,watcher]
def score (a title : E) :=
  let plot := (klist "文本" ["阴谋活动","廷达罗斯之嗅","空想事件"]).has title
  let friendly := either (title.eq (txt "希望之光")) (both (moduleIs "AHR") inner)
  let add := either (roleIs a "祭品") (both ((f "y").eq (rule "MC.R3"))
    ((klist "文本" ["连续杀人","自杀"]).has title))
  let total := plus (Stock.uneasy a)
    (.cond add (sub (Stock.count a "密") (Stock.count a "希")) (.n 0))
  E.cond plot (Stock.localPlot a) (.cond friendly (Stock.friendly a)
    (.cond (a.eq (card "AI")) (Dusk.totalPhysical a) total))
def reaches (a title : E) :=
  let step := E.cond (a.eq (card "教主")) (.n 2) (.n 1)
  let easier := (klist "文本" ["前兆","送葬","冲动杀人"]).has title
  let prophet := every [owns "MZ.R9",roleIs a "平民",anyOf "预言家" live (roleIs (v "预言家") "预言家")]
  let need := plus (threshold a) (.cond (title.eq (txt "猎奇杀人")) step (.n 0))
  let actual := plus (score a title) (plus (.cond easier step (.n 0)) (.cond prophet (.n 1) (.n 0)))
  le need actual
def eligible : Formula :=
  let a := (v "候选").first
  let d := (v "候选").second
  ⟨"G8.通过","候选",.pair cardT areaT,.bit,
    every [live.has a,no (forbidden a),either (forced a d) (reaches a (findTitle actual))]⟩

def getActors : Formula :=
  ⟨"G8.当事域","区域",areaT,seqT cardT,
   .cond (crowd actual) noItems
      (keep "验当事" multiple cardT (.call eligible.key ((v "验当事").pair (v "区域"))))⟩
def passed := either (no (empty actors)) (boards.has actorZone)
def occurrenceCount := E.bin .count (f "occurred") (f "day")
def cat := byCard.eq (card "黑猫")
def cult := byCard.eq (card "教主")
def introGain := E.cond cat (.n 1) (.cond (actual.eq (event "MC.E8")) (.n 2)
    (.cond (actual.eq (event "MC.E11")) (.n 0) (.n 1)))
def gainAtEntry := both passed (moduleIs "MC")
def dayRecord (field : String) :=
  E.cond passed ((f field).cat (one (f "day"))) (f field)
def facts :=
  let names := E.cond (boards.has actorZone) (fields [text actorZone])
    (collect "角色名" actors textT (text (v "角色名")))
  (fields [text actual,text (f "day"),text (inc occurrenceCount)]).cat names
def publicResult :=
  let brief := Death.announce "事件" (fields [publicName,.cond passed (txt "发生") (txt "未发生")])
  brief.cat (.cond passed (Death.privateJ "发生依据" facts) noMessages)
def plan (id : E) := E.call "G8.段列" id
def directPlan :=
  let row := plan actual
  E.cond cat (one (missing.pair (.n 0))) (.cond cult (row.cat row) row)
def repeatFor (xs : E) :=
  E.cond (boards.has actorZone) (one xs) (.bin .replicate actors.size xs)
def virtual (use : E) :=
  let a := v "虚位卡"
  flat "虚位卡" actors locT (.call Death.virtualLocation.key
    ((a.pair (atArea a)).pair ((roleIs a "双胞胎").pair use)))

def prepare (detective : E) : Flow.Patch :=
  [("eventActors",.call getActors.key detective),
   ("actorZone",.cond meeting byZone nowhere)]
def reset (invoke : Bool) : Flow.Patch :=
  [("eventPrev",.empty .seq (.opt cardT)),("eventAgents",.empty .seq (.opt seatT)),
   ("eventMoved",noItems),("eventOld",noLoc),("eventBatch",.empty .seq impactT),
   ("called",.b invoke),("eventVirtual",.b false),("virtual",virtual (.b false)),
   ("eventStart",E.size (.field .past "loop")),("eventSerial",Stock.nowId)]
def onOccurrence : Flow.Patch := reset false ++
  [("eventKey",actual),("eventTitle",publicName),("eventReal",passed),
   ("firstHit",both passed (occurrenceCount.eq (.n 0))),
   ("occurred",dayRecord "occurred"),("inLoop",dayRecord "inLoop"),
   ("meter",.cond gainAtEntry (Dusk.up introGain) (f "meter")),
   ("eventTracks",repeatFor directPlan)]
def callPre : Flow.Patch :=
  [("eventActors",.cond (crowd calledKey) noItems (one (card "AI"))),
   ("actorZone",.cond (crowd calledKey) (area "都市") nowhere)]
def onCall : Flow.Patch := reset true ++
  [("eventKey",calledKey),("eventTitle",f "callTitle"),("eventReal",.b false),
   ("firstHit",.b false),("eventTracks",one (plan calledKey))]
def areaSelectable := both (byCard.eq (card "仙人")) (boards.has (atArea byCard))
def predicted (detective : E) := either meeting (no (empty (.call getActors.key detective)))
def initialExits (d : E) : List (E × Machine.Exit) :=
  [(no (predicted d),Flow.jump "事件尾"),(both (predicted d) areaSelectable,Flow.jump "七虚位"),
   (both (predicted d) (no areaSelectable),Flow.jump "七段")]
def detectiveOrigin := atArea (card "大人物")
def chooseZone := Dusk.origins (card "大人物")
def areaOffer := collect "虚实" (Death.words ["实","虚"]) Round.optionT ((v "虚实").pair noTexts)
def projected := Flow.x.first.eq (txt "虚")
def opening : List Machine.Node :=
  [Flow.std "七事件" 300 [] Flow.silent (Flow.next "事件尾") (guard := Stock.blankDay),
   {key := "七事件",point := 301,talk := History.discussion,
    guard := both (no Stock.blankDay) (no detectiveChoice),
    effect := ⟨onOccurrence,publicResult,initialExits detectiveOrigin,prepare detectiveOrigin⟩},
   {key := "七事件",point := 301,talk := History.discussion,
    guard := both (no Stock.blankDay) detectiveChoice,offer := .select History.author chooseZone,wire := "area",
    effect := ⟨onOccurrence,(Death.privateJ "选择" (fields [text Flow.x])).cat publicResult,
      initialExits Flow.x,prepare Flow.x⟩},
   Flow.std "七虚位" 302 [("eventVirtual",projected),("virtual",virtual projected)]
     (Death.privateJ "选择" (fields [Flow.x.first])) (Flow.next "七段")
     (.select History.author areaOffer) "choice",
   {key := "七调用",point := 303,talk := History.discussion,
    effect := ⟨onCall,Flow.silent,Flow.fork (calledKey.eq missing) "友好续成" "七段",callPre⟩}]
def openAccess :=
  [(300,[]),(301,((prepare detectiveOrigin) ++ onOccurrence).map Prod.fst),
   (302,["eventVirtual","virtual"]),(303,(callPre ++ onCall).map Prod.fst)]

end Rule.Event
