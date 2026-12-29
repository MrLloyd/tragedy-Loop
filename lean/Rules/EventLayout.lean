import Rules.DuskFlow

/-! G8 的有限数据。段地址只含事件键和该效果内的序数，调用使用按原键
    和实参静态展开的段列，不从标签文本解释指令。 -/
namespace Rule.Event
open Casting Deal

def stageT := Ty.pair eventT .nat
def planT := seqT stageT
def stagesT := seqT planT
def noPlan := E.empty .seq stageT
def noItems := E.empty .seq cardT
def noAreas := E.empty .seq areaT
def noLoc := E.empty .seq locT
def noSeat := E.lit (.null seatT)
def noCard := E.lit (.null cardT)
def noEvent := E.lit (.null eventT)
def noTexts := E.empty .seq textT
def noExposure := E.empty .seq (.pair cardT roleT)
def noMessages := E.empty .seq msgT
def one := E.one .seq
def plus := E.bin .add
def test (x : E) (xs : List String) := (klist "事件" xs).has x
def cardElse := card ""
def nowhere := area "候场"
def missing := event ""

structure Impact where
  adds : E := Stock.noCounts
  removes : E := Stock.noCounts
  moves : E := noLoc
  deaths : E := Death.empty
  exposures : E := noExposure
  attachments : E := .empty .seq placeT
  blocked : E := noAreas
  lock : E := noItems
  meter : E := .n 0
  evening : E := .b false
  midnight : E := .b false
  chase : E := .b false
  world : E := .b false
  grant : E := .b false
  forbid : E := .b false
  invoke : E := noEvent
  previous : E := noCard
  agent : E := noSeat
  messages : E := noMessages

def impactT : Ty :=
  [seqT countT,seqT countT,seqT locT,Death.bagTy,seqT (.pair cardT roleT),
   seqT placeT,seqT areaT,seqT cardT,.nat,.bit,.bit,.bit,.bit,.bit,.bit,
   .opt eventT,.opt cardT,.opt seatT].foldr Ty.pair (seqT msgT)
def Impact.data (q : Impact) : E :=
  [q.adds,q.removes,q.moves,q.deaths,q.exposures,q.attachments,q.blocked,q.lock,
   q.meter,q.evening,q.midnight,q.chase,q.world,q.grant,q.forbid,q.invoke,
   q.previous,q.agent].foldr E.pair q.messages
def partT := Joint.part impactT
def rowT := Joint.row impactT
def tableT := Joint.tableT impactT
def idle := Joint.sure (Impact.data {})
def skip := one idle
def afterCols (n : Nat) (x : E) := (List.range n).foldl (fun a _ => a.second) x
def col (i : Nat) (x : E) := (afterCols i x).first
def atIndex (xs i defaultValue : E) := get (.bin .index xs i) defaultValue
def head (xs defaultValue : E) := get (nth xs) defaultValue
def withoutHead (xs : E) (t : Ty) (otherwise : E) :=
  collect "余下" (.un .range (sub xs.size (.n 1))) t
    (atIndex xs (inc (v "余下")) otherwise)

def initial : Row :=
  [("eventEnd",.b false),("madNight",.b false),("hounds",.many .seq .nat []),
   ("blockExpiry",.many .seq (.pair .nat areaT) []),("moveLocks",.many .seq (.pair .nat cardT) []),
   ("eventBan",.many .seq cardT []),("callTitle",.key "文本" ""),("called",.b false),
   ("actorZone",.key "区域" "候场"),("eventKey",.key "事件" ""),("eventTitle",.key "文本" ""),
   ("eventStart",.n 0),("eventTracks",.many .seq planT []),("eventVirtual",.b false),
   ("eventBatch",.many .seq impactT []),("eventSelected",.many .seq partT []),
   ("eventPrev",.many .seq (.opt cardT) []),("eventAgents",.many .seq (.opt seatT) []),
   ("eventMoved",.many .seq cardT []),("eventOld",.many .seq locT []),
   ("eventSerial",.n 0),("eventReal",.b false)]

def key := f "eventKey"
def called := f "called"
def actors := f "eventActors"
def tracks := f "eventTracks"
def batch := f "eventBatch"
def frozen := f "eventSelected"
def source := f "eventSerial"
def slot := v "当事序"
def actor := atIndex actors slot cardElse
def actorZone := f "actorZone"
def track := atIndex tracks slot noPlan
def ordinal := head track (missing.pair (.n 0))
def previous := get (atIndex (f "eventPrev") slot noCard) cardElse
def agent := get (atIndex (f "eventAgents") slot noSeat) (seat "J")
def leader := get (f "leader") (seat "0")
/-- ⑤傀儡调用 AI 时，外层和嵌套事件共用本阶段的剧作家决定权。 -/
def owner := E.cond (every [called,moduleIs "AHR",(f "phase").eq (txt "5")]) (seat "J")
  (.cond (either called (test key
    ["BTX+.E4","LL.E5","MZ.E7","HSA.E10","WM.E9","AHR.E11"])) leader (seat "J"))
def currentZone (a : E) :=
  E.cond (live.has a) (lookup "查虚位" (f "virtual") a (atArea a)) nowhere
def zoneNow := E.cond (boards.has actorZone) actorZone (currentZone actor)
def neighbors :=
  let a := v "同区卡"
  keep "同区卡" live cardT ((currentZone a).eq zoneNow)
def other := keep "另一人" neighbors cardT (neg (v "另一人") actor)
def rest := keep "余人" live cardT (neg (v "余人") previous)
def fresh := plus Stock.nowId slot
def whenLoss (p : E) := E.cond p (Death.loss fresh) Death.empty
def request (a : E) := Death.death fresh a
def kill (xs : E) := E.fold "同批" "联合" xs Death.empty
  ((v "联合").cat (request (v "同批")))
def oneDeath (a : E) : Impact := {deaths := request a}
def fixed (q : Impact) := one (Joint.sure q.data)
def selected (xs : E) (q : Impact) := Joint.choice owner xs q.data
def target (xs : E) (q : Impact) :=
  collect "所选" xs partT (selected (fields [text (v "所选")]) q)
def t := v "所选"
def move (a z : E) := one (a.pair z)

end Rule.Event
