import Rules.Stock
namespace Rule.Round
open Casting Deal History Flow Stock

def chooser := E.cond ((f "phase").eq (txt "6")) (.call "G5.轮值" (.n 0)) (seat "J")
def args0 := E.empty .seq textT
def act (name : String) (args : E := args0) := (txt name).pair args
def singleton (name : String) (args : E := args0) := grantOne (act name args)
def endOption := singleton "结束"
def choice (who xs : E) := grantOne (msg who "选择" xs)
def endMsg (who : E) := choice who (fields [txt "结束"])
def privateArgs := choice author x.second
def asLabels (name : String) (vs : E) :=
  collect "选项" vs optionT (act name (v "选项"))
def cards (which : String) := fieldsOf "手牌行" (f which) instanceT

def stashed : Patch := [("serial",nowId),("sources",grantOne nowId)]
def register : Patch := [("used",usedNext)]
def submitted : Patch := register ++ [("tokens",expr "G3.收支")]
def stockClear : Patch := [("removes",noCounts),("adds",noCounts),("moves",.empty .seq locT),
    ("sources",.empty .seq .nat)]
def afterBatch (name : String) (base : Nat) (follow : String) : List Node :=
  [std (name ++ "提交") base submitted silent (next (name ++ "尾")),
   std (name ++ "尾") (base+1) stockClear silent (next follow)]

def leader := E.call "G5.轮值" (.n 0)
def hasScholar := isLive (card "学者")
def initialRequests :=
  let cat := E.cond (isLive (card "黑猫")) (value (pos "神社") (token "密") (.n 1)) noCounts
  let scholar := flat "种" (klist "种类" ["友","不安","密"]) countT
    (.cond (x.second.has (text (v "种"))) (value (fromCard (card "学者")) (v "种") (.n 1)) noCounts)
  (cat,scholar)
def sense := every [moduleIs "WM",(f "day").eq (.n 1),le (.n 1) meter]
def senseOptions :=
  (singleton "放弃").cat (collect "感应人" live optionT (act "感应" (fields [text (v "感应人")])))
def senseAdd :=
  flat "被指定" live countT (request (v "被指定") "友" 2 (x.second.has (text (v "被指定"))))

def arrivals : List Node :=
  [std "登场" 15 [("loc",expr "G5.登场")] silent (next "日初"),
   std "日初" 16 [] silent (next "开始放置") (guard := no sense),
   std "日初" 16 (stashed ++ [("adds",senseAdd)])
     (choice (grantOne leader) (.cond (empty x.second) (fields [txt "放弃"]) x.second))
     (fork (empty x.second) "开始放置" "感应提交")
     (.select (grantOne leader) senseOptions) "choice" (guard := sense)] ++
  afterBatch "感应" 17 "开始放置" ++
  [std "开始放置" 19 [phase "2"] silent (next "后手放置")]

def played := E.pair (v "左列") (v "右列")
def placeAt (key nextKey stage : String) (who : E) : Node :=
  std key 20 (phase stage :: patch placeWrites played) (.call "G6.暗置消息" played)
    (next nextKey) (.matchRows (grantOne who) (.call "G6.张数" who)
      (.call "G6.手牌" who) (.call "G6.落点" who)) "play"

def following := E.call "G2.跟随" (f "moves")
def follows (r : E) := fields [text (get r (card ""))]
def followMenu := collect "从者候选" following optionT (act "跟随" (follows (v "从者候选")))
def followChosen := get (nth (keep "从者选择" following (.opt cardT)
  ((follows (v "从者选择")).eq x.second))) (.lit (.null cardT))
def relocated (r : E) : Patch :=
  register ++ [("loc",.call "G2.移位" (.pair (f "moves") r)),("hermit",.b false),("origins",.empty .seq locT)]

def closeMovement : String × E := ("settledLoc",.empty .seq locT)

def placement : List Node :=
  [placeAt "后手放置" "放置0" "3" (seat "J"),
   placeAt "放置0" "放置1" "3" leader,
   placeAt "放置1" "放置2" "3" (.call "G5.轮值" (.n 1)),
   placeAt "放置2" "翻开" "4" (.call "G5.轮值" (.n 2)),
   std "翻开" 21 (patch revealWrites) silent (next "方向"),
   std "方向" 22 (stashed ++ [("moves",expr "G6.移动"),
       ("settledLoc",settledPositions (expr "G6.移动") true)]) silent (next "方向提交"),
   std "方向提交" 23 (closeMovement :: relocated (get (nth following) (.lit (.null cardT)))) silent (next "方向尾")
     (guard := following.size.eq (.n 1)),
   std "方向提交" 23 (closeMovement :: relocated followChosen) (grantOne (msg people "跟随" x.second)) (next "方向尾")
     (.select people followMenu) "choice" (guard := lt (.n 1) following.size),
   std "方向尾" 24 stockClear silent (next "邪教"),
   std "邪教" 25 [("ignored",.empty .seq placeT)] silent (next "增加")
     (guard := empty (expr "G6.邪教")),
   std "邪教" 25 [("ignored",.call "G6.解无视" x.second)] privateArgs (next "增加")
     (.select author (asLabels "禁密" (expr "G6.邪教标签"))) "choice" (guard := no (empty (expr "G6.邪教"))),
   std "增加" 26 (stashed ++ [("adds",.call "G6.增加" (f "ignored"))]) silent (next "增加提交")] ++
   afterBatch "增加" 27 "减少" ++
   [std "减少" 29 (stashed ++ [("removes",.call "G6.减少" (f "ignored"))]) silent (next "减少提交")] ++
   afterBatch "减少" 30 "回收" ++
   [std "回收" 32 (phase "5" :: patch recoverWrites) silent (next "五强制")]

def budget : List (Nat × List String) :=
  let take := ["serial","sources","adds","removes","moves"]
  let post := ["used","tokens"]
  let clear := stockClear.map Prod.fst
  [(10,take),(11,post),(12,clear),(13,[]),(14,["phase"]),(15,["loc"]),(16,take),(17,post),
   (18,clear),(19,["phase"]),(20,["zones","placedAt","phase"]),(21,["zones"]),(22,"settledLoc"::take),
   (23,["loc","used","hermit","origins","settledLoc"]),(24,clear),(25,["ignored"]),(26,take),(27,post),(28,clear),
   (29,take),(30,post),(31,clear),(32,["zones","placedAt","phase"])]
end Rule.Round
