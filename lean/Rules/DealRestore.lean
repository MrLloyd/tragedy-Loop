import Rules.DealLayout
namespace Rule.Deal
open Casting

def initialMeter : E :=
  .cond ((klist "模组" ["WM","AHR","MC"]).has (f "m")) (.un .just (.n 0)) (.lit (.null .nat))

def coverTemp (reset : Bool) : E :=
  let r := v "制作项"
  let replacement := E.one .seq ((card "临时工？").pair r.second)
  let main := if reset then r.first.pair common else r
  flat "制作项" roles ordT
    (.cond (r.first.eq (card "临时工")) ((E.one .seq main).cat replacement) (.one .seq r))

def restoreLoc : E :=
  let a := v "复原卡"
  let ready := both (neg a.first (card "转校生"))
    (imp (a.first.eq (card "神灵")) (le (get (ex "loop") (.n 1)) (f "loop")))
  let z := E.cond (a.first.eq (card "手下")) (f "henchman") (castOrigin a)
  flat "复原卡" roster locT
    (.cond (both ready (present z)) (.one .seq (a.first.pair (get z (area "候场")))) (.empty .seq locT))

def appear : E :=
  let student := every [seen "转校生", (ex "day").eq (.un .just (f "day"))]
  let temp := (f "dead").has (card "临时工")
  let place := fun (a z : String) (test : E) =>
    E.cond (both test (no ((v "已经出现").has (card a))))
      (.one .seq ((card a).pair (area z))) (.empty .seq locT)
  .bind "已经出现" (fieldsOf "已现" (f "loc") cardT)
    ((place "转校生" "学校" student).cat (place "临时工？" "都市" temp))

def rotate : E :=
  let start := get (f "leader") (seat "0")
  let i := E.cond (start.eq (seat "0")) (.n 0) (.cond (start.eq (seat "1")) (.n 1) (.n 2))
  let j := get (.bin .mod (.bin .add i (v "偏移")) (.n 3)) (.n 0)
  get (.bin .index (klist "席" ["0","1","2"]) j) start

def initialWrites : List Write :=
  [⟨"meter","G5.初槽"⟩,⟨"territory","G5.领地"⟩,⟨"roleMap","G5.初始身份"⟩]

def restoreWrites : List Write :=
  [⟨"day","G5.置一"⟩,⟨"loc","G5.复原"⟩,⟨"dead","G5.清死"⟩,
   ⟨"roleMap","G5.重装"⟩,⟨"tokens","G5.清筹"⟩,⟨"meter","G5.复槽"⟩,⟨"territory","G5.领地"⟩,
   ⟨"attached","G5.清附着"⟩,⟨"keyDays","G5.清密钥"⟩,⟨"banAttachment","G5.清禁附着"⟩,
   ⟨"placedAt","G6.清证"⟩,⟨"locked","G5.清限"⟩,⟨"free","G5.清限"⟩,⟨"protection","G5.清限"⟩,
   ⟨"origins","G5.清视作"⟩,⟨"hermit","G5.清远行"⟩]

def prevWrites : List Write :=
  [⟨"hasPrev","G5.已有上轮"⟩,⟨"prevLoc","G5.存所在"⟩,⟨"prevDead","G5.存死"⟩,
   ⟨"prevTokens","G5.存筹"⟩,⟨"prevMeter","G5.存槽"⟩]

def restoreRoots : Library :=
  [⟨"G5.首队长","队长",seatT,.opt seatT,.un .just (v "队长")⟩,
   ⟨"G5.手下","初区",areaT,.opt areaT,.un .just (v "初区")⟩,
   pureDef "G5.交替" (.opt seatT) (.un .just (.call "G5.轮值" (.n 1))),
   ⟨"G5.轮值","偏移",.nat,seatT,rotate⟩,
   pureDef "G5.置一" .nat (.n 1),
   pureDef "G5.下一轮" .nat (inc (f "loop")),
   pureDef "G5.下一日" .nat (inc (f "day")),
   pureDef "G5.已有上轮" .bit (.b true),
   pureDef "G5.存所在" (seqT locT) (f "loc"),
   pureDef "G5.存死" (seqT cardT) (f "dead"),
   pureDef "G5.存筹" (seqT countT) (f "tokens"),
   pureDef "G5.存槽" (.opt .nat) (f "meter"),
   pureDef "G5.初始身份" (seqT ordT) (coverTemp false),
   pureDef "G5.初槽" (.opt .nat) initialMeter,
   pureDef "G5.领地" (.opt areaT) (ex "territory"),
   pureDef "G5.复原" (seqT locT) restoreLoc,
   pureDef "G5.清死" (seqT cardT) (.empty .seq cardT),
   pureDef "G5.重装" (seqT ordT) (coverTemp true),
   pureDef "G5.清筹" (seqT countT) (.empty .seq countT),
   pureDef "G5.复槽" (.opt .nat) (.cond (moduleIs "WM") (f "meter") initialMeter),
   pureDef "G5.清密钥" (seqT .nat) (.empty .seq .nat),
   pureDef "G5.清附着" (seqT placeT) (.bin .replicate (f "attached").size (pos "库存")),
   pureDef "G5.清禁附着" .bit (.b false),
   pureDef "G5.清限" (seqT cardT) (.empty .seq cardT),
   pureDef "G5.清视作" (seqT locT) (.empty .seq locT),
   pureDef "G5.清远行" .bit (.b false),
   pureDef "G5.登场" (seqT locT) ((expr "G5.新登场").cat (f "loc")),
   pureDef "G5.新登场" (seqT locT) appear,
   pureDef "G5.生者" (seqT cardT) liveExpr,
   pureDef "G6.清证" (seqT witnessT) (.empty .seq witnessT)]

end Rule.Deal
