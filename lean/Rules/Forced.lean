import Rules.Acts
namespace Rule.Round
open Casting Deal History Flow Stock

def jointT := Ty.pair Joint.strings payloadT
def jointData (r : E) := r.second.second
def jointMoves (sx : E) := flat "移动项" sx locT (jointData (v "移动项")).second.second.first
def fifthFactors : E :=
  let a := v "五源"
  let z := v "五区"
  let t := v "五目标"
  let k := v "五种"
  let emptyGroup := Joint.sure (args0.pair (effect (adds := noCounts)))
  let group := fun g xs => Joint.group jointT g (Joint.optionalEmpty xs emptyGroup)
  let j := fun args tags r => Joint.choice (seat "J") (fields args) ((fields tags).pair r)
  let tag := Dusk.label a (current a)
  let areas := Dusk.origins a
  let targets := flat "五区" areas cardT (listAt z)
  let shrink := collect "五目标" (excluding targets a) (Joint.part jointT)
    (j [text t] [tag "减"] (effect (removes := add t "不安" 1)))
  let flee := flat "五区" areas (Joint.part jointT)
    (collect "五目标" (adjacent z) (Joint.part jointT)
      (j [text z,text t] [join (text a) (txt "/移动")]
        (effect (moves := grantOne (a.pair t)) (origins := grantOne (a.pair z)))))
  let moveTokens := flat "五目标" (other a) (Joint.part jointT)
    (collect "五种" (carried a) (Joint.part jointT)
      (j [text t,text k] [tag "转移"] (transfer (fromCard a) (fromCard t) k)))
  let shifted := group (both (a.eq (card "御神木")) (ignores a)) moveTokens
  let afraid := group (both (skill a "胆小鬼") (le (.n 2) (uneasy a))) flee
  let doctor := group (both (skill a "心理医生") (le (.n 1) meter)) shrink
  let ghosts := keep "五目标" live cardT
    (either ((atArea t).eq (atArea a)) ((atArea t).eq (atStart a)))
  let haunted := collect "五目标" ghosts (Joint.part jointT)
    (j [text t] [tag "加"] (effect (adds := add t "不安" 1)))
  let insert := fun xs gs => E.fold "五源" "先前组" xs (.empty .seq (Joint.row jointT))
    (gs.cat (v "先前组"))
  (insert (f "dead") (group ((current a).eq (role "鬼魂")) haunted)).cat
    (insert live (shifted.cat (afraid.cat doctor)))

def forcedTable := expr "G12.五强制"
def forcedRoots := [
  pureDef "G12.五强制" (Joint.tableT jointT)
    (keep "五行" (Joint.product jointT fifthFactors) (Joint.row jointT)
      (.call "G2.相容" (jointMoves (v "五行"))))]
def forcedRow : Row :=
  [("jointChoice",.many .seq (Joint.part jointT) []),("behind",.many .seq textT [])]

/-- 只有转移项同时有扣和加。每个这样的项占用原格一枚，普通扣除先取，
同点新增不补入原格。完整参数和请求仍在 jointChoice 中。 -/
def forcedCredits (xs debits : E) : E :=
  let data := jointData (v "五项")
  let src := (v "占用项").first
  let covered := allOf "占用项" data.second.first
    (le (total (v "同批扣") src) (total (f "tokens") src))
  .bind "同批扣" debits (flat "五项" xs countT (.cond covered data.first noCounts))

def forcedAssembly : Patch :=
  let xs := f "jointChoice"
  let data := jointData (v "五项")
  let collectAll := fun ty q => flat "五项" xs ty q
  let size := E.cond (empty xs) (.n 1) xs.size
  let ids := collect "五号" (.un .range size) .nat (.bin .add nowId (v "五号"))
  let debits := collectAll countT data.second.first
  let origins := collectAll locT data.second.second.second.first
  [("serial",nowId),("sources",ids),("behind",collectAll textT (v "五项").second.first),
   ("adds",forcedCredits xs debits),("removes",debits),
   ("moves",jointMoves xs),("origins",origins),
   ("settledLoc",settledPositions (jointMoves xs) false origins)]
def force (asking : Bool) : Node :=
  let who := Joint.audience jointT forcedTable
  let chosen := if asking then Joint.selected jointT "强制" forcedTable x else Joint.first jointT forcedTable
  {key := "五强制", point := 33,talk := discussion,
   guard := both (no (empty forcedTable)) (if asking then no (empty who) else empty who),
   offer := if asking then .select who (Joint.menu "强制" forcedTable) else .auto,
   wire := if asking then "choice" else "",
   effect := ⟨forcedAssembly,Joint.receipts (f "jointChoice"),next "五提交",[("jointChoice",chosen)]⟩}
def fifthWrite (target : E) : Patch :=
  [closeMovement,("used",(f "sources").cat (f "used")),("tokens",expr "G3.收支")] ++ (relocated target).drop 1
def forceSubmit (asking : Bool) : Node :=
  let sel := if asking then followChosen else get (nth following) (.lit (.null cardT))
  let extra := if asking then grantOne (msg people "跟随" x.second) else silent
  std "五提交" 34 (fifthWrite sel) ((Dusk.backstage (f "behind")).cat extra) (next "五尾")
    (if asking then .select people followMenu else .auto) (if asking then "choice" else "")
    (guard := if asking then lt (.n 1) following.size else following.size.eq (.n 1))
def forced : List Node :=
  [force false,force true,forceSubmit false,forceSubmit true,
   std "五尾" 35 stockClear silent (next "五步尾"),
   std "六强制" 37 stashed silent (next "六提交")] ++ afterBatch "六" 38 "六步尾"
def forceBudget : List (Nat × List String) :=
  [(33,"jointChoice"::forcedAssembly.map Prod.fst),(34,(fifthWrite followChosen).map Prod.fst),
   (35,stockClear.map Prod.fst),(37,stashed.map Prod.fst),(38,submitted.map Prod.fst),(39,stockClear.map Prod.fst)]
end Rule.Round

