import Rules.Placement
import Rules.DeathFlow
import Rules.Retry

namespace Rule.Friendly
open Casting Deal History Flow Stock Round

def argsT := seqT textT
def keyT := Ty.pair cardT .nat
def queryT := Ty.pair seatT (.opt keyT)
def giftT := Ty.pair .nat .bit
def useT := Ty.pair keyT (.pair areaT (.pair textT argsT))
def choiceT := Ty.pair optionT useT
def stampT := Ty.pair .nat (.pair .nat textT)
def recordT := Ty.pair stampT (.pair seatT keyT)
def markT := Ty.pair .nat (.pair cardT roleT)
def candidateT := Ty.pair seatT useT
def refusalT := Ty.pair .nat candidateT
def initial : Row :=
  [("activeUse",.null useT),("outerUse",.null useT),
   ("friendUses",.many .seq recordT []),("friendMarks",.many .seq markT []),
   ("friendRejected",.null refusalT),
   ("friendTree",.many .seq (.pair .nat .nat) []),
   ("followTargets",.many .seq cardT [])]
def absentKey := E.lit (.null keyT)
def absentUse := E.lit (.null useT)
def emptyUse := ((card "").pair (.n 0)).pair ((area "").pair ((txt "").pair args0))
def active := get (f "activeUse") emptyUse
def actor := active.first.first
def index := active.first.second
def later := active.second.second.first
def params := active.second.second.second
def declared := v "声明"
def byKey (a : E) (i : Nat) := a.pair (.n i)
def hasKey (a : E) (name : String) (i : Nat := 1) := a.eq (byKey (card name) i)
def explicit (k : String) (n : Nat := 1) := hasKey active.first k n
def argAt (xs : E) (n : Nat) := get (nth xs n) (txt "")
def param (i : Nat) := argAt params i
def actorSeat := chooser
def ownerGroup := grantOne actorSeat
def stamp := (f "loop").pair ((f "day").pair (f "phase"))
def entitle := (f "phase").eq (txt "5")
def giftList (a : E) : E :=
  .fold "角色项" "能力列" (.lit Constants.characters) (.empty .seq giftT)
    (.cond ((v "角色项").first.eq a) (charGifts (v "角色项")) (v "能力列"))
def giftAt (key : E) : E :=
  get (.bin .index (giftList key.first) (sub key.second (.n 1))) ((E.n 0).pair (.b false))
def usable (owner key once : E) : E :=
  let r := v "曾用"
  let same := E.cond once (r.first.first.eq (f "loop"))
    (both (r.first.eq stamp) (r.second.first.eq owner))
  no (anyOf "曾用" (f "friendUses") (both (r.second.second.eq key) same))
def regular (p : E) := p.pair absentKey
def opposite := (moduleIs "AHR").cond inner (.b false)
def traitT := Ty.key "特性"
def trait (xs : E) (s : String) := xs.has (.key "特性" s)

/-- 第一分量为有效无视，另两位分别记录强制无视、傀儡授权。希望优先于绝望。 -/
def immunity (a : E) : E :=
  let r := v "所查身份"
  let traits := E.fold "身份项" "特性列" identities (.empty .seq traitT)
    (.cond ((idName (v "身份项")).eq r) (idTraits (v "身份项")) (v "特性列"))
  let t := v "基础特性"
  let force := someOf [trait t "必定无视友好",lt (.n 0) (count a "绝"),
    both (r.eq (role "纸老虎")) (le (.n 2) (uneasy a))]
  let puppet := trait t "傀儡无视友好"
  let convert := owns "AHR.R6"
  let any := someOf [trait t "无视友好",force,puppet,both (r.eq (role "密钥")) (owns "LL.R9")]
  let yes := both ((count a "希").eq (.n 0)) any
  .bind "所查身份" (current a) (.bind "基础特性" traits
    (yes.pair ((every [yes,force,no convert]).pair (both yes (either convert puppet)))))

def authorized (owner key limit : E) : E :=
  let a := key.first
  let flags := v "授权标志"
  let high := le limit (.cond opposite (uneasy a) (friendly a))
  let independent := either (both (hasKey key "医生") (le (.n 2) (friendly a)))
    (both (hasKey key "上位存在") (le (.n 1) (friendly a)))
  .cond (isJ owner) (.bind "授权标志" (.call "G7.无视" a)
    (either (both flags.second.second high) (both flags.first independent))) high

def tokenNames := klist "种类" ["友","不安","密","护","希","绝"]
def typed (xs : E) (key : E) (deflt : E) (name : String) : E :=
  .fold name ("解." ++ name) xs deflt
    (.cond ((text (v name)).eq key) (v name) (v ("解." ++ name)))
def asCard (k : E) := typed entities k (card "") "卡名"
def asArea (k : E) := typed (.cat boards (grantOne (area "远方"))) k (area "") "地名"
def asToken (k : E) := typed tokenNames k (token "") "名种"
def asPos (k : E) := E.cond ((Finale.texts "地" boards).has k) (fromArea (asArea k)) (fromCard (asCard k))
def asRule (k : E) := typed (collect "索引规则" rules ruleT (ruleId (v "索引规则"))) k (rule "") "剧名"
def asIndex (k : E) := E.cond (k.eq (txt "1")) (.n 1) (.n 2)
def noneRows := E.empty .seq argsT
def singleRow := grantOne args0
def emptyTexts := E.empty .seq textT
def areas := boards.cat (grantOne (area "远方"))
def allExcept (xs a : E) (key := "其余") := keep key xs cardT (neg (v key) a)
def fromZone (z : E) := listAt z
def charAttr (a : E) (tag : String) :=
  let c := v "属性行"
  anyOf "属性行" (.lit Constants.characters)
    (both (c.first.eq a) ((charAttrs c).has (.key "属性" tag)))
def height (a : E) : E :=
  let c := v "限度行"
  .fold "限度行" "原限度" (.lit Constants.characters) (.n 0)
    (.cond (c.first.eq a) (get (charLimit c) (.n 0)) (v "原限度"))

def corpseT := Ty.pair textT (.pair areaT .nat)
def virtualCorpses : E :=
  .lit (.many .seq corpseT (boardNames.flatMap fun z => [1,2,3].map fun n =>
    .pair (.key "文本" (z ++ "#" ++ toString n)) (.pair (.key "区域" z) (.n n))))
def corpses (z : E) : E :=
  let e := v "尸密"
  let actual := keep "尸" (f "dead") cardT ((atArea (v "尸")).eq z)
  let numbers := keep "尸密" virtualCorpses corpseT
    (both (e.second.first.eq z) (le e.second.second (amount (fromArea z) "密")))
  (Finale.texts "尸名" actual).cat
    (.cond (moduleIs "HSA") (fieldsOf "密尸" numbers textT) args0)

end Rule.Friendly
