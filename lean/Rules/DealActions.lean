import Rules.DealPlace
namespace Rule.Deal
open Casting

def atArea (a : E) := lookup "实区" (f "loc") a (area "候场")
def involved (a : E) : E :=
  let z := (v "作用牌").second
  let board := both (a.eq (card "幻想")) (z.eq (fromArea (atArea a)))
  keep "作用牌" (v "所有明牌") shownT (either (z.eq (fromCard a)) board)
def hasKind (xs : E) (s : String) := xs.has (action s)
def switchAreas (xs : List String) (origin : E) : E :=
  lookup "坐标位" (.lit (.many .seq (.pair areaT areaT)
    ((boardNames.zip xs).map fun (a,b) => .pair (.key "区域" a) (.key "区域" b)))) origin origin

/-- 每个方向码只问一次出现性。斜与横、竖分别异或，三向同现为原坐标。 -/
def motion : E :=
  let a := v "移卡"
  let cards := v "方向袋"
  let h := hasKind cards "横向移动"
  let v' := hasKind cards "竖向移动"
  let d := hasKind cards "斜向移动"
  let barred := either (hasKind cards "禁止移动") (both (owns "MZ.R7") (hasKind cards "禁止友好"))
  let z := v "起点"
  let hDest := E.cond (neg h d) (switchAreas ["神社","医院","学校","都市"] z) z
  let to := E.cond (neg v' d) (switchAreas ["都市","学校","医院","神社"] hDest) hDest
  let apply := every [boards.has z,no barred,someOf [h,v',d]]
  .bind "所有明牌" shown (flat "移卡" live locT
    (.bind "起点" (atArea a) (.bind "方向袋" (fieldsOf "取方向" (involved a) actionT)
      (.cond apply (.one .seq (a.pair to)) (.empty .seq locT)))))

def sublists (xs : E) : E :=
  let partials := v "已选集"
  let add := collect "子集" partials (seqT placeT) ((E.one .seq (v "可选")).cat (v "子集"))
  let rev := E.fold "位置" "倒序" xs (.empty .seq placeT) ((E.one .seq (v "位置")).cat (v "倒序"))
  .fold "可选" "已选集" rev (.one .seq (.empty .seq placeT)) (partials.cat add)
def cultChoiceT := Ty.pair (.opt areaT) (seqT placeT)
def cultRowT := Ty.pair cardT (seqT cultChoiceT)
def cultSelectionT := Ty.pair cardT cultChoiceT
def cultMenu : E :=
  let a := v "邪教徒"
  let r := v "区"
  let canUse := both (a.eq (card "大人物")) (present (f "territory"))
  let other := get (f "territory") (atArea a)
  let home := E.cond (both canUse (neg other (atArea a))) (.one .seq other) (.empty .seq areaT)
  let rooms := (E.one .seq (atArea a)).cat home
  let nearby := collect "同室"
    (keep "同区卡" live cardT ((atArea (v "同区卡")).eq r)) placeT (fromCard (v "同室"))
  let scope := (E.one .seq (fromArea r)).cat nearby
  let targets := keep "被禁" (v "禁密位置") placeT (scope.has (v "被禁"))
  let nonempty := keep "非空" (sublists targets) (seqT placeT) (no (empty (v "非空")))
  let opts := flat "区" rooms cultChoiceT
    (collect "无视组" nonempty cultChoiceT ((E.un .just r).pair (v "无视组")))
  let pass := E.one .seq (.pair (.lit (.null areaT)) (.empty .seq placeT))
  let bans := collect "禁位"
    (keep "禁密牌" shown shownT ((v "禁密牌").first.eq (action "禁止密谋"))) placeT (v "禁位").second
  .bind "禁密位置" bans
    (flat "邪教徒" live cultRowT (.cond (isRole a "邪教徒")
      (.one .seq (a.pair (pass.cat opts))) (.empty .seq cultRowT)))

def effectT := Ty.pair actionT (.pair tokenT (.pair .nat .bit))
def increments : E :=
  .lit (.many .seq effectT
    (([("友好+1","友",1,false),("友好+2","友",2,false),("不安+1","不安",1,false),
       ("不安+2","不安",2,false),("不安-1","不安",1,true),("密谋+1","密",1,false),
       ("密谋+2","密",2,false),("希望+1","希",1,false),("绝望+1","绝",1,false)]
      : List (String × String × Nat × Bool)).map fun (a,k,n,down) =>
      .pair (.key "牌" a) (.pair (.key "种类" k) (.pair (.n n) (.b down)))))

def impacts (decrease z traveler isBoard : E) : E :=
  let row := v "作用项"
  let here := v "作用袋"
  let has := fun (s : String) (guard : E) =>
    anyOf "作用项" here (both (row.first.eq (action s)) guard)
  let forbidFriend := has "禁止友好" (no (both traveler (row.second.eq z)))
  let forbidPlot := both (v "可禁密") (has "禁止密谋" (no ((v "无视位").has row.second)))
  let entry := v "行动数"
  let k := entry.second.first
  let kind := E.cond (both (v "多希") (row.first.eq (action "希望+1"))) (action "友好+1") row.first
  let valid := every [entry.first.eq kind, entry.second.second.second.eq decrease,
    imp isBoard (k.eq (token "密")), imp (k.eq (token "密")) (no (v "禁密")),
    imp (k.eq (token "不安")) (no (v "禁不安")), imp (k.eq (token "友")) (no (v "禁友"))]
  let request := (z.pair k).pair entry.second.second.first
  .bind "禁密" forbidPlot (.bind "禁友" forbidFriend (.bind "禁不安" (has "禁止不安" (.b true))
    (flat "作用项" here countT (flat "行动数" increments countT
      (.cond valid (.one .seq request) (.empty .seq countT))))))

/-- 每个子批在自己的盘上重取作用袋，保持重数。G3 由上层统一提交。 -/
def amounts (down : Bool) : E :=
  let a := v "收牌卡"
  let z := v "版图"
  let cardPart := flat "收牌卡" live countT
    (.bind "作用袋" (involved a)
      (impacts (.b down) (fromCard a) ((klist "身份" ["时间旅者","次元旅者"]).has (dealRole a)) (.b false)))
  let boardPart := flat "版图" allBoards countT
    (.bind "作用袋" (keep "版图牌" (v "所有明牌") shownT ((v "版图牌").second.eq z))
      (impacts (.b down) z (.b false) (.b true)))
  let n := E.bin .count (v "明牌种") (action "禁止密谋")
  let k := E.bin .count (v "明牌种") (action "希望+1")
  let omen := both (moduleIs "WM") (le (.n 3) (get (f "meter") (.n 0)))
  .bind "所有明牌" shown (.bind "明牌种" (fieldsOf "牌种" (v "所有明牌") actionT)
    (.bind "多希" (le (.n 2) k)
      (.bind "可禁密" (either (n.eq (.n 1)) omen) (cardPart.cat boardPart))))

def actionRoots : Library :=
  [pureDef "G6.移动" (seqT locT) motion,
   pureDef "G6.邪教" (seqT cultRowT) cultMenu,
   ⟨"G6.无视","各项",seqT cultSelectionT,seqT placeT,
     flat "一项" (v "各项") placeT (v "一项").second.second⟩,
   ⟨"G6.增加","无视位",seqT placeT,seqT countT,amounts false⟩,
   ⟨"G6.减少","无视位",seqT placeT,seqT countT,amounts true⟩]

end Rule.Deal
