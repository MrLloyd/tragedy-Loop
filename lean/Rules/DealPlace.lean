import Rules.DealGive
namespace Rule.Deal
open Casting

def targetOf (e : E) := get e.second.second (pos "无位置")
def allBoards := klist "位置" boardNames
def busy : E :=
  let e := v "暗牌"
  let hidden := both ((zoneName e).eq (zone "暗置")) (no (isJ (holder e)))
  flat "暗牌" (f "zones") placeT (.cond hidden (.one .seq (targetOf e)) (.empty .seq placeT))

def targets (p : E) : E :=
  let a := v "可落卡"
  let jEx := (klist "身份" ["狼人","预言家"]).has (dealRole a)
  let hEx := both (f "banAttachment") ((f "attached").has (fromCard a))
  let ok := both (neg a (card "幻想")) (no (.cond (isJ p) jEx hEx))
  let cards := flat "可落卡" live placeT (.cond ok (.one .seq (fromCard a)) (.empty .seq placeT))
  .bind "主人公已占" (.cond (isJ p) (.empty .seq placeT) busy)
    (keep "候选落点" (allBoards.cat cards) placeT (no ((v "主人公已占").has (v "候选落点"))))

def sizeFor (p : E) := E.cond (both (isJ p) (no ((f "keyDays").has (f "day")))) (.n 3) (.n 1)
def play := v "放置"
def playsT := Ty.pair instanceT placeT

/-- 域取组合与单射的积，两个坐标已在同一个事件内校验，逐下标配对。 -/
def pairs : E :=
  let i := v "下标"
  let cardOpt := E.bin .index play.first i
  let targetOpt := E.bin .index play.second i
  let a := get cardOpt (uniqueCard (seat "J") (action "无牌") (.n 0))
  collect "下标" (.un .range play.first.size) playsT (a.pair (get targetOpt (pos "无位置")))

def hidden (whereAt : E) := (zone "暗置").pair (.un .just whereAt)
def placeZones : E :=
  let row := v "待放"
  let placed := v "所放"
  let dst := E.fold "所放" "牌区" (v "此次") row.second
    (.cond (placed.first.eq row.first) (hidden placed.second) (v "牌区"))
  .bind "此次" pairs (collect "待放" (f "zones") entryT (row.first.pair dst))

def placementOwner := (get (nth play.first) (uniqueCard (seat "J") (action "无牌") (.n 0))).first
def witness : E :=
  .bind "原合法" (.call "G6.落点" placementOwner)
    ((f "placedAt").cat (collect "放证" play.first witnessT ((v "放证").pair (v "原合法"))))
def secretMsg : E :=
  let a := v "私牌"
  let payload := flat "私牌" pairs textT (fields [text (kindOf a),text a.first.second.second,text a.second])
  .one .seq (msg (.one .seq placementOwner) "暗置" payload)

def reveal : E :=
  let e := v "牌面"
  collect "牌面" (f "zones") entryT
    (.cond ((zoneName e).eq (zone "暗置")) (e.first.pair ((zone "明置").pair e.second.second)) e)

def shownT := Ty.pair actionT placeT
def shown := expr "G6.明牌"
def revealed : E :=
  let e := v "场上"
  flat "场上" (f "zones") shownT (.cond ((zoneName e).eq (zone "明置"))
    (.one .seq ((kindOf e).pair (targetOf e))) (.empty .seq shownT))

def limitedCards : E :=
  let a := v "限用牌"
  flat "限用牌" (.lit Constants.actions) (.pair (.key "阵营") actionT)
    (.cond (limited a) (.one .seq (a.first.pair a.second.first))
      (.empty .seq (.pair (.key "阵营") actionT)))

def recovery (oneHope once isHope revealed old : E) : E :=
  .cond (both oneHope isHope) (vacant "除外")
    (.cond revealed (.cond once (vacant "已用") (vacant "手中")) old)

def returnZones : E :=
  let a := v "回收牌"
  let once := (v "轮限").has ((side (holder a)).pair (kindOf a))
  let dest := recovery (v "单希") once ((kindOf a).eq (action "希望+1"))
    ((zoneName a).eq (zone "明置")) a.second
  .bind "轮限" limitedCards
    (.bind "单希" ((E.bin .count (fieldsOf "取明牌" shown actionT) (action "希望+1")).eq (.n 1))
      (collect "回收牌" (f "zones") entryT (a.first.pair dest)))

def placeWrites : List Write := [⟨"zones","G6.暗置"⟩,⟨"placedAt","G6.留证"⟩]
def revealWrites : List Write := [⟨"zones","G6.翻开"⟩]
def recoverWrites : List Write := [⟨"zones","G6.回收"⟩,⟨"placedAt","G6.清证"⟩]

def placeRoots : Library :=
  [⟨"G6.暗置","放置",playT,seqT entryT,placeZones⟩,
   ⟨"G6.留证","放置",playT,seqT witnessT,witness⟩,
   ⟨"G6.暗置消息","放置",playT,seqT msgT,secretMsg⟩,
   ⟨"G6.落点","原主",seatT,seqT placeT,targets (v "原主")⟩,
   ⟨"G6.张数","原主",seatT,.nat,sizeFor (v "原主")⟩,
   pureDef "G6.翻开" (seqT entryT) reveal,
   pureDef "G6.回收" (seqT entryT) returnZones,
   pureDef "G6.明牌" (seqT shownT) revealed]

end Rule.Deal
