import Rules.FriendlyDomain
namespace Rule.Friendly
open Casting Deal History Flow Stock Round

def publicTargets (u : E) : E :=
  let args := u.second.second.second
  let first := argAt args 0
  let valid := (Finale.texts "可公卡" entities).cat (Finale.texts "可公区" boards)
  let candidates := fields [first,u.second.second.first]
  .cond (hasKey u.first "鉴别员")
    (fields [first,argAt args 1])
    (keep "目标名" candidates textT (valid.has (v "目标名")))
def announcement (owner u : E) : E :=
  let a := v "使用"
  let info := (fields [text a.first.first,text a.first.second]).cat (publicTargets a)
  let t := a.second.second.first
  let behind := a.second.second.second.cat (.cond (t.eq (txt "")) args0 (fields [t]))
  .bind "使用" u ((Finale.publicMsg "友好声明" info).cat (grantOne (msg (grantOne owner) "参数" behind)))

def fiveMenu := menu (regular (seat "J"))
def fiveUse := declaredUse (regular (seat "J")) x
def fivePatch : Patch := [("activeUse",.un .just fiveUse)]
def fiveMessage := announcement (seat "J") fiveUse
def fiveJump : Machine.Exit := jump "拒绝判定"

/-- K 按声明者与完整参数相等。C 从实际历史取投影，不用曾拒绝次数、幕后回应类型或日志长度分段。 -/
def sections := ["loop","day","phase","meter","loc","dead","tokens","attached","locked","free",
  "blocked","territory","inLoop","friendRejected"]
def priorT : Ty :=
  [stampT,Ty.many .set locT,Ty.many .set cardT,Ty.many .set countT,Ty.many .bag placeT,
    Ty.many .set cardT,Ty.many .set cardT,Ty.many .set areaT,Ty.opt areaT].foldr Ty.pair (seqT .nat)

def rowField (past : Bool) (k : String) : E :=
  if past then get (.bin .index (v ("历史." ++ k)) (v "前缀号")) (f k) else f k

def conditions (past : Bool) (u : E) : E :=
  let r := rowField past
  let key := u.first
  let relevant := v "涉及"
  let names := (fields [text key.first,u.second.second.first]).cat u.second.second.second
  let keyDate := (r "loop").pair ((r "day").pair (r "phase"))
  let relevantCard := fun k => relevant.has (text k)
  let cards := fun k => E.un (.cast .set)
    (keep "范围卡" (r k) cardT (relevantCard (v "范围卡")))
  let locations := E.un (.cast .set)
    (keep "来源地" (r "loc") locT (relevantCard (v "来源地").first))
  let guard := both (hasKey key "刑警" 2) ((v "相关筹").first.second.eq (token "护"))
  let counts := E.un (.cast .set)
    (keep "相关筹" (r "tokens") countT (either guard (relevantCard (v "相关筹").first.first)))
  let on := E.un (.cast .bag) (keep "相关附着" (r "attached") placeT (relevantCard (v "相关附着")))
  let dates := E.cond (hasKey key "刑警") (r "inLoop") (.empty .seq .nat)
  let territory := E.cond (hasKey key "大人物") (r "territory") (.lit (.null areaT))
  let moving := matchesGift key [("仙人",1),("小女孩",2),("幻想",1)]
  let restriction := fun k => E.cond moving (cards k) (.empty .set cardT)
  let blocked := E.cond moving (.un (.cast .set) (r "blocked")) (.empty .set areaT)
  .bind "涉及" names
    ([keyDate,locations,cards "dead",counts,on,restriction "locked",restriction "free",
      blocked,territory].foldr E.pair dates)

def priorRow (u : E) : E :=
  let meterAt := get (rowField true "meter") (.n 0)
  let rejected := rowField true "friendRejected"
  let defaultRow := (E.n 0).pair ((seat "J").pair emptyUse)
  let entry := get rejected defaultRow
  let event := E.cond (both (present rejected) (entry.first.eq (v "前缀号")))
    (.un .just entry.second) (.lit (.null candidateT))
  (meterAt.pair (conditions true u)).pair event

def retryTableT := Retry.rowTy candidateT priorT
def historyRows (u : E) : E :=
  let currentDate := every [(rowField true "loop").eq (f "loop"),(rowField true "day").eq (f "day"),
    (rowField true "phase").eq (f "phase")]
  let rows := flat "前缀号" (.un .range (v "历史.loop").size) retryTableT
    (.cond currentDate (grantOne (priorRow u)) (.empty .seq retryTableT))
  sections.foldr (fun k xs => .bind ("历史." ++ k) (.field .past k) xs) rows

def retryAllowed (intent pureRise u rows : E) :=
  E.call "项目裁定.有效声明"
    (((moduleIs "WM").pair (meter.pair (conditions false u))).pair ((pureRise.pair intent).pair rows))

def allowCandidate (p u : E) : E :=
  let checkPrior := every [(f "phase").eq (txt "6"),no (isJ p),present (f "friendRejected"),
    no (both (moduleIs "WM") (lt meter (.n 30)))]
  .cond checkPrior (retryAllowed (.un .just (p.pair u)) (.b false) u (historyRows u)) (.b true)
def effectiveMenu (q : E) : E :=
  fieldsOf "有效项"
    (keep "候选项" (offeredRows q) choiceT (allowCandidate q.first (v "候选项").second)) optionT
def increaseMeter := mapMeter (inc meter)
def refusalMeter := E.cond (moduleIs "WM") increaseMeter (f "meter")
/-- 拒绝写入本条边后的历史行。批次来源号可能领先历史长度，不能充当该行下标。 -/
def refused := E.un .just ((E.field .past "loop").size.pair (actorSeat.pair active))
def declined := x.first.eq (txt "拒绝")
def innerUse := present (f "outerUse")

def response : E :=
  let flags := v "无视标志"
  let never := someOf [innerUse,isJ actorSeat,(klist "卡" ["护士","局外人","模仿犯"]).has actor,
    no flags.first]
  let yes := singleton "接受"
  let deny := singleton "拒绝"
  .bind "无视标志" (.call "G7.无视" actor)
    (.cond never yes (.cond flags.second.first deny (yes.cat deny)))

def contacts := E.cond (moduleIs "LL") (unique ((f "沟通").cat (grantOne actor))) (f "沟通")
def lockedB : E :=
  let key := v "压制卡"
  let halt := both ((f "y").eq (rule "LL.R5"))
    (anyOf "压制卡" entities (both ((current key).eq (role "关键人物")) (lt (.n 0) (count key "希"))))
  let met := every [moduleIs "LL",owns "LL.R11",(f "phase").eq (txt "6"),le (.n 6) contacts.size,
    no halt,empty (f "winners")]
  let b := keep "字母席" Finale.indexed (.pair seatT .nat)
    ((Finale.letterOf (v "字母席")).eq (txt "B"))
  .cond met (fieldsOf "获胜" b seatT) (f "winners")

/-- 接受时即登记发动与限次。锁胜和其后中断均不撤销登记。 -/
def useRecord := stamp.pair (actorSeat.pair active.first)
def nextUses := (f "friendUses").cat (grantOne useRecord)
def coded := fields [text actorSeat,text actor,text index]
def acceptPatch (r : E) : Patch :=
  [("meter",.cond r refusalMeter (f "meter")),
   ("friendRejected",.cond r refused (f "friendRejected")),
   ("沟通",.cond r (f "沟通") contacts),
   ("winners",.cond r (f "winners") lockedB),
   ("raises",either (f "raises") (both r (moduleIs "WM"))),
   ("activeUse",.cond r absentUse (f "activeUse")),
   ("followTargets",.empty .seq cardT),
   ("friendUses",.cond r (f "friendUses") nextUses),
   ("completed",.cond r (f "completed") ((f "completed").cat (grantOne coded)))]
def announceResponse (r : E) := E.cond r (Finale.publicMsg "拒绝" (fields [text actor])) silent

/-- 已知是有限个互斥情形之一时，对前面的情形逐项取补。末项只在其余项均为假时出现。 -/
def firstRoute : List (E × String) → String → List (E × Machine.Exit)
  | [], last => next last
  | (g,k)::xs,last => (g,jump k) :: (firstRoute xs last).map fun (p,d) => (both (no g) p,d)

def responseNodes : List Node :=
  let opts := expr "G7.回应"
  let automatic := opts.size.eq (.n 1)
  let autoDeny := (get (nth opts) (act "")).first.eq (txt "拒绝")
  let after (r : E) := fork (both (no r) (empty lockedB)) "友好发动" "任意步尾"
  [std "拒绝判定" 201 (acceptPatch autoDeny) (announceResponse autoDeny)
    (after autoDeny) (guard := automatic),
   std "拒绝判定" 201 (acceptPatch declined)
    ((choice author (fields [x.first])).cat (announceResponse declined)) (after declined)
    (.select author opts) "choice" (guard := no automatic)]

def declarationRoots : Library :=
  [pureDef "G7.回应" (seqT optionT) response,
   ⟨"G7.有效友好","查询",queryT,seqT optionT,effectiveMenu (v "查询")⟩,
   Retry.formula candidateT priorT]

end Rule.Friendly
