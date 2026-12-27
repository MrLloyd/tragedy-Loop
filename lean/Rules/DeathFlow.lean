import Rules.DeathScene
import Rules.Stock

/-! G2/G3 现场接口。预写只冻结本批联合结果，死亡、耗护、复活与标志
    在同一批正式提交。F4 从提交前后的表产生公开消息。 -/
namespace Rule.Death
open Casting Deal

def phys := Stock.amount
def pieces := Stock.count
def anxiety := Stock.uneasy
def intrigue := Stock.localPlot
def living : E :=
  keep "死亡在场" (f "loc") locT (live.has (v "死亡在场").first)
def immortal (a : E) : E :=
  let id := v "查不死"
  let tiger := every [moduleIs "HSA",(v "当前身份").eq (role "纸老虎"),le (.n 2) (anxiety a)]
  .bind "当前身份" (current a) (both (no tiger) (anyOf "查不死" identities
    (both ((idName id).eq (v "当前身份")) ((idTraits id).has (.key "特性" "不死")))))

def guardStock : E :=
  let a := v "持护卡"
  .un (.cast .bag) (flat "持护卡" live cardT (.bin .replicate (pieces a "护") a))

def protection : E :=
  let stock := E.pair guardStock (f "soldier")
  let immune := keep "查不死卡" live cardT (immortal (v "查不死卡"))
  living.pair ((E.un (.cast .set) (f "protection")).pair
    ((E.un (.cast .set) immune).pair stock))

def payload : E :=
  let z := v "版图密格"
  let a := v "修正卡"
  let stock := collect "版图密格" boards (.pair areaT .nat) (z.pair (phys (fromArea z) "密"))
  let correction := collect "修正卡" live (.pair cardT (.pair .nat .nat))
    (a.pair ((pieces a "绝").pair (pieces a "希")))
  (f "serial").pair (living.pair ((f "virtual").pair
    (stock.pair (((f "y").eq (rule "LL.R2")).pair correction))))

/-- LL.R2 版图密是同一冻结盘的 P(z)，包括不安定因子死亡时的都市判定。 -/
def areaPlot (z : E) := E.call plot.key (z.pair (expr "G10.实参").second)

def frozen := f "frozenDeath"
def newDeaths := E.un (.cast .seq) frozen.first
def originT := Ty.pair cardT (.pair roleT (.pair .bit .bit))
def originsFor (xs : E) : E :=
  let a := v "本批死者"
  let r := v "死亡身份"
  let key := someOf [r.eq (role "关键人物"),
    both (r.eq (role "不安定因子")) (le (.n 2) (areaPlot (Deal.area "都市"))),
    both (r.eq (role "偏执狂")) (owns "WM.R10")]
  let diver := either (r.eq (role "深潜者"))
    (both (r.eq (role "无面者")) (le (.n 2) Stock.meter))
  collect "本批死者" xs originT
    (.bind "死亡身份" (current a) (a.pair (r.pair (key.pair diver))))
def origins := originsFor newDeaths
def minusGuards : E :=
  let t := v "护卫格"
  let spent := collect "耗护卡" (.un (.cast .seq) frozen.second.first)
    (.pair placeT tokenT) ((fromCard (v "耗护卡")).pair (token "护"))
  let rest := sub t.second (.bin .count (v "已耗") t.first)
  .bind "已耗" spent (flat "护卫格" (f "tokens") countT
    (.cond (lt (.n 0) rest) (.one .seq (t.first.pair rest)) (.empty .seq countT)))

def union (xs ys : E) := unique (xs.cat ys)
def deadAfter := union
  (keep "原尸" (f "dead") cardT (no ((f "revived").has (v "原尸")))) newDeaths
def marksAfter := E.cond (moduleIs "LL") (union (f "死亡") newDeaths) (f "死亡")
def freshHero := both frozen.second.second (no ((f "demands").has (txt "主人公死亡")))
def demandsAfter := E.cond freshHero ((f "demands").cat (words ["主人公死亡"])) (f "demands")
def heroMessage := E.cond freshHero (announce "主人公死亡" (words [])) nothing

def prepareWrites : List Write := [⟨"frozenDeath","G3.冻结死亡"⟩]
def commitWrites : List Write :=
  [⟨"dead","G3.死亡集"⟩,⟨"tokens","G3.护余"⟩,⟨"死亡","G3.死亡标志"⟩,
   ⟨"demands","G3.要求"⟩,⟨"actualDeaths","G3.死亡边"⟩,⟨"deathOrigins","G3.死亡来源"⟩]

/-- 与来源同一边提交时，用来源式作实参。来源式仅在预写时求值一次。 -/
def prepare (requests : E) : List (String × E) :=
  [("frozenDeath",.call "G3.冻结请求" requests)]

def flowLibrary : Library :=
  [pureDef "G3.冻结死亡" changesTy (.call "G3.冻结请求" (f "deathRequests")),
   ⟨"G3.冻结请求","全请求",bagTy,changesTy,.call resolve.key (protection.pair (v "全请求"))⟩,
   pureDef "G3.死亡集" (seqT cardT) deadAfter,
   pureDef "G3.护余" (seqT countT) minusGuards,
   pureDef "G3.死亡标志" (seqT cardT) marksAfter,
   pureDef "G3.要求" (seqT textT) demandsAfter,
   pureDef "G3.死亡边" (seqT cardT) newDeaths,
   pureDef "G3.死亡来源" (seqT originT) origins,
   pureDef "G3.主死公告" messages heroMessage,
   pureDef "G10.实参" payloadTy payload] ++ scenes

end Rule.Death
