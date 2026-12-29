import Rules.DealActions
namespace Rule.Deal
open Casting

def compatible (moves : E) : E :=
  let a := v "指令一"
  let b := v "指令二"
  allOf "指令一" moves (allOf "指令二" moves (imp (a.first.eq b.first) (a.second.eq b.second)))

def permitted (a destination : E) : E :=
  let start := atArea a
  let target := v "目的"
  let forbidden := anyOf "卡册" (.lit Constants.characters)
    (both ((v "卡册").first.eq a) ((charBans (v "卡册")).has target))
  let free := either ((f "free").has a)
    (both ((f "dead").has a) ((current a).eq (role "丧尸")))
  let hermit := every [a.eq (card "仙人"),f "hermit",target.eq (area "远方")]
  let allow := every [either (boards.has target) hermit,no ((f "locked").has a),
    no ((f "blocked").has start),no ((f "blocked").has target),either free (no forbidden)]
  .bind "目的" destination (.cond allow target start)

def directMove (moves : E) : E :=
  let e := v "位置项"
  let chosen := lookup "取目的" moves e.first e.second
  collect "位置项" (f "loc") locT (e.first.pair (permitted e.first chosen))

def protectedCards : E :=
  let a := v "保护对象"
  let ok := both (neg a (card "从者"))
    (((klist "卡" ["大人物","大小姐"]).cat (f "protection")).has a)
  .cond (live.has (card "从者")) (keep "保护对象" live cardT ok) (.empty .seq cardT)

def follow (moves : E) (origins : E := f "origins") : E :=
  let a := v "被跟随"
  let co := (lookup "视作起点" origins a (atArea a)).eq (atArea (card "从者"))
  let moved := neg (lookup "实移" (v "直接移位") a (atArea a)) (atArea a)
  let options := flat "被跟随" (expr "G2.保护") (.opt cardT)
    (.cond (both co moved) (.one .seq (.un .just a)) (.empty .seq (.opt cardT)))
  .cond (compatible moves)
    (.bind "直接移位" (.call "G2.直接" moves)
      (.bind "可跟随" options
        (.cond (empty (v "可跟随")) (.one .seq (.lit (.null cardT))) (v "可跟随"))))
    (.empty .seq (.opt cardT))

/-- G3 的第一步只结清非从者位置。齐参步与原始提交共用资格公式，
    胆小鬼选定的视作起点必须来自本次参数。未拆分时保留空表。 -/
def settledPositions (moves : E) (direction : Bool) (origins : E := f "origins") : E :=
  let xs := v "本批移动"
  let others := keep "直接卡" xs locT (neg (v "直接卡").first (card "从者"))
  let report := E.call "G2.直接" others
  let split := if direction then E.b true else lt (.n 1) (follow xs origins).size
  .bind "本批移动" moves (.cond (empty xs) (.empty .seq locT)
    (.cond split report (.empty .seq locT)))

def relocate (moves selected : E) : E :=
  let servant := card "从者"
  let row := v "移动项"
  let replace := both (row.first.eq servant) (present selected)
  let followTo := lookup "跟随去向" (v "直接移位") (get selected servant) (atArea servant)
  .bind "直接移位" (.call "G2.直接" moves)
    (collect "移动项" (v "直接移位") locT
      (.cond replace (servant.pair (permitted servant followTo)) row))

def moveRoots : Library :=
  [⟨"G2.相容","直接",seqT locT,.bit,compatible (v "直接")⟩,
   ⟨"G2.跟随","直接",seqT locT,seqT (.opt cardT),follow (v "直接")⟩,
   ⟨"G2.移位","本批",.pair (seqT locT) (.opt cardT),seqT locT,
     relocate (v "本批").first (v "本批").second⟩,
   ⟨"G2.直接","直接",seqT locT,seqT locT,directMove (v "直接")⟩,
   pureDef "G2.保护" (seqT cardT) protectedCards]

def cultLabelT := Ty.pair (seqT textT) (seqT placeT)

/-- 标签仅作对照表的第一投影。解码重取同盘的第二投影，无字符串指令或分隔符解析。 -/
def cultLabels : E :=
  let actor := v "本能力"
  let prior := v "已赋"
  let selection := v "所选"
  let room := E.cond (present selection.first) (text (get selection.first (area "远方"))) (txt "放弃")
  let ignored := collect "无视处" selection.second textT (text (v "无视处"))
  let label := (fields [text actor.first,room]).cat (ignored.cat (fields [txt ";"]))
  let result := (prior.first.cat label).pair (prior.second.cat selection.second)
  let seed := E.one .seq (.pair (.empty .seq textT) (.empty .seq placeT))
  .fold "本能力" "已有赋值" (expr "G6.邪教") seed
    (flat "已赋" (v "已有赋值") cultLabelT (collect "所选" actor.second cultLabelT result))

def labelRoots : Library :=
  [pureDef "G6.邪教标签" (seqT (seqT textT)) (fieldsOf "禁密标签" (expr "G6.邪教对照") (seqT textT)),
   ⟨"G6.解无视","标签",seqT textT,seqT placeT,
     lookup "取忽略" (expr "G6.邪教对照") (v "标签") (.empty .seq placeT)⟩,
   pureDef "G6.邪教对照" (seqT cultLabelT) cultLabels]

end Rule.Deal
