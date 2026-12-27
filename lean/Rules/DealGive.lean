import Rules.DealRestore
namespace Rule.Deal
open Casting

def copies (row : E) := row.second.second.first
def limited (row : E) := row.second.second.second.first
def group (row : E) := row.second.second.second.second
def uniqueCard (owner kind n : E) := owner.pair (kind.pair n)
def vacant (name : String) := (zone name).pair (.lit (.null placeT))
def inHand (a : E) := a.pair (vacant "手中")
def zoneName (e : E) := e.second.first
def kindOf (e : E) := e.first.second.first
def holder (e : E) := e.first.first
def ownKind (p : E) := E.cond (isJ p) (action "绝望+1") (action "希望+1")
def deals := klist "席" ["0","1","2","J"]

def beyond : E := someOf [owns "BTX+.R13",owns "AHR.R11",owns "LL.R12"]
def prevF (a : E) : E :=
  let n := fun k => lookup "上轮筹" (f "prevTokens") ((fromCard a).pair (token k)) (.n 0)
  .bin .add (n "友") (n "希")

/-- 读取复原后的在场者，上一轮数值只可通过 hasPrev 门控。 -/
def grantConditions : E :=
  let a := v "现卡"
  let fragment := isRole a "因果残片"
  let high := every [fragment,liveAt (f "prevLoc") (f "prevDead") a,le (.n 2) (prevF a)]
  let story := both (isRole a "叙述者") (le (.n 3) (get (f "prevMeter") (.n 0)))
  let history := fun p => both (f "hasPrev") (anyOf "现卡" live p)
  let h := someOf [f "dueGrant",both beyond ((f "loop").eq (f "loops")),history (either high story)]
  let d := someOf [both (moduleIs "AHR") ((f "loop").eq (.n 1)),
    both beyond ((E.bin .mod (f "loop") (.n 2)).eq (.un .just (.n 0))),
    history (both fragment ((f "prevDead").has a))]
  h.pair d

def stock : E :=
  let e := v "旧牌"
  let extra := (klist "牌" ["希望+1","绝望+1"]).has (kindOf e)
  let stored := E.cond ((zoneName e).eq (zone "除外")) e (e.first.pair (vacant "库存"))
  flat "旧牌" (f "zones") entryT (.cond extra (.one .seq stored) (.empty .seq entryT))

def dealBase (owner : E) : E :=
  let row := v "牌表行"
  let fixed := (group row).eq (.key "牌组" "基础")
  let extra := both (moduleIs "AHR") ((group row).eq (.key "牌组" "AHR"))
  let permitted := both (row.first.eq (side owner)) (either fixed extra)
  let serial := inc (v "编号")
  flat "牌表行" (.lit Constants.actions) entryT
    (.cond permitted
      (collect "编号" (.un .range (copies row)) entryT (inHand (uniqueCard owner row.second.first serial)))
      (.empty .seq entryT))

def dealGrant (owner old : E) : E :=
  let row := v "本种"
  let count := (keep "本种" old entryT
    (both ((holder row).eq owner) ((kindOf row).eq (ownKind owner)))).size
  E.one .seq (inHand (uniqueCard owner (ownKind owner) (inc count)))

def getsCard (owner condition : E) := E.cond (isJ owner) condition.second condition.first
def dealt : E :=
  let p := v "发给"
  let old := v "已发"
  let row := old.cat (dealBase p)
  .bind "授牌条件" (expr "G6.授予")
    (.fold "发给" "已发" deals stock
      (.cond (getsCard p (v "授牌条件")) ((dealGrant p old).cat row) row))

def hand (owner zones : E) : E :=
  let e := v "手中项"
  let mine := both ((holder e).eq owner) ((zoneName e).eq (zone "手中"))
  flat "手中项" zones instanceT (.cond mine (.one .seq e.first) (.empty .seq instanceT))

def dealingMessages : E :=
  let p := v "持有人"
  let grant := msg seats "授予" (fields [text p,text (ownKind p),txt "1"])
  let sent := v "已通知"
  let grants := E.cond (getsCard p (v "授牌条件")) ((E.one .seq grant).cat sent) sent
  let a := v "亮给本人"
  let handMsg := msg (.one .seq p) "手牌"
    (flat "亮给本人" (hand p (v "新去向")) textT (fields [text a.second.first,text a.second.second]))
  .bind "新去向" (expr "G6.发牌") (.bind "授牌条件" (expr "G6.授予")
    (.fold "持有人" "已通知" deals (.empty .seq msgT) (grants.cat (.one .seq handMsg))))

def giveWrites : List Write := [⟨"zones","G6.发牌"⟩,⟨"dueGrant","G6.清到期"⟩]
def giveRoots : Library :=
  [pureDef "G6.发牌消息" (seqT msgT) dealingMessages,
   pureDef "G6.清到期" .bit (.b false),
   pureDef "G6.发牌" (seqT entryT) dealt,
   pureDef "G6.授予" (.pair .bit .bit) grantConditions,
   ⟨"G6.手牌","原主",seatT,seqT instanceT,hand (v "原主") (f "zones")⟩]

end Rule.Deal
