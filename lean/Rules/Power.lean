import Rules.Cycle
import Rules.DuskRequests

namespace Rule.Round
open Casting Deal History Flow Stock
def stampT := Ty.pair .nat (.pair textT (.pair textT textT))
def stamp (owner key : E) := (f "day").pair ((f "phase").pair (owner.pair key))
def spent (owner : E) (key span : String) :=
  let u := v "完成行"
  let sameDay := u.first.eq (f "day")
  let same := match span with
    | "日" => sameDay
    | "阶段" => both sameDay (u.second.first.eq (f "phase"))
    | _ => E.b true
  let has := if span == "轮" && key == "移动" then E.b true else u.second.second.first.eq owner
  (keep "完成行" (f "actDone") stampT (every [same,has,u.second.second.second.eq (txt key)])).size
def fresh (owner : E) (key : String) (span := "阶段") := (spent owner key span).eq (.n 0)
def excluding (xs a : E) := keep "排除" xs cardT (neg (v "排除") a)
def near (a z : E) := (grantOne a).cat (excluding (listAt z) a)
def adjacent (z : E) := E.cond (boards.has z)
  ((grantOne (switchAreas ["神社","医院","学校","都市"] z)).cat
    (grantOne (switchAreas ["都市","学校","医院","神社"] z))) (.empty .seq areaT)
def kinds := klist "种类" ["友","不安","密","护","希","绝"]
def carried (a : E) := keep "可移交物" kinds tokenT (lt (.n 0) (rawCount a (v "可移交物")))
/-- G2 无视谓词取 G7.无视 的有效大类位，含傀儡，受希望压制。 -/
def ignores (a : E) := (E.call "G7.无视" a).first
def skill (a : E) (s : String) :=
  let r := v "身份判"
  let is := fun k => r.eq (role k)
  let faceless := is "无面者"
  let wonder := both (is "怪杰") ((E.bin .mod (f "day") (.n 3)).eq (.un .just (.n 0)))
  let extra := match s with
    | "主谋" => someOf [wonder,is "深潜者",both faceless (le (.n 2) meter)]
    | "传谣人" => someOf [wonder,both faceless (le meter (.n 1)),
      both (is "不安定因子") (le (.n 2) (areaPlot (area "学校")))]
    | _ => E.b false
  E.bind "身份判" (current a) (either (is s) extra)

def noMoves := E.empty .seq locT
def payloadT := Ty.pair (seqT countT) (.pair (seqT countT) (.pair (seqT locT)
  (.pair (seqT locT) (.pair Death.bagTy .bit))))
def effect (adds := noCounts) (removes := noCounts) (moves := noMoves)
    (origins := noMoves) (deaths := Death.empty) (fail := E.b false) : E :=
  adds.pair (removes.pair (moves.pair (origins.pair (deaths.pair fail))))
def powerT := Ty.pair optionT (.pair stampT payloadT)
def oneAct (owner : E) (key : String) (z : E) (args : List E) (payload : E) :=
  let label := act "能力" (fields (owner :: txt key :: z :: args))
  grantOne (label.pair ((stamp owner (txt key)).pair payload))
def noneAct := E.empty .seq powerT
def enabled (cond results : E) := E.cond cond results noneAct
def together (xs : List E) := xs.foldr E.cat noneAct
def powers (s : String) (xs acts : E) := flat s xs powerT acts
def targetBonus (a k : E) := effect (value a k (.n 1))
def transfer (a b k : E) := effect (value b k (.n 1)) (value a k (.n 1))
def allPlot := sumOf "尸密" (f "dead") (localPlot (v "尸密"))
def anyRole (a : E) (rs : List String) := (klist "身份" rs).has (current a)
def everyTarget (a z : E) : E :=
  let who := text a
  let free := fun k => fresh who k
  let use := fun k => oneAct who k (text z)
  let can := fun r k => both (skill a r) (free k)
  let t := v "同区卡"
  let k := v "种类选"
  let d := v "相邻"
  let rest := excluding (listAt z) a
  let peopleHere := near a z
  let bonus := fun key => use key [text t] (targetBonus (fromCard t) (token key))
  let plotPoints := E.cond (boards.has z) ((collect "同区卡" peopleHere placeT (fromCard t)).cat (grantOne (fromArea z)))
    (collect "同区卡" peopleHere placeT (fromCard t))
  let two := fun key source ks => powers "种类选" (klist "种类" ks)
    (use key [text source,text k] (targetBonus (fromCard source) k))
  let move := grantOne (t.pair d)
  let origin := E.cond (t.eq a) (grantOne (a.pair z)) noMoves
  together [
    enabled (can "主谋" "密") (powers "密落" plotPoints
      (use "密" [text (v "密落")] (targetBonus (v "密落") (token "密")))),
    enabled (can "偏执狂" "偏执狂") (two "偏执狂" a ["密","不安"]),
    powers "同区卡" peopleHere (together [
      enabled (can "传谣人" "不安") (bonus "不安"),
      enabled (can "布道者" "友") (bonus "友"),
      enabled (every [skill a "魔术师",fresh who "移动" "轮",le (.n 1) (uneasy t)])
        (powers "相邻" (adjacent z) (use "移动" [text t,text d] (effect (moves := move) (origins := origin)))),
      enabled (both (skill a "童谣") (fresh who "童谣" "轮")) (two "童谣" t ["友","不安"])]),
    enabled (both (can "叙述者" "移交") (le (.n 1) meter))
      (powers "同区卡" rest (powers "受者" (excluding rest t) (powers "种类选" (carried t)
        (use "移交" [text t,text (v "受者"),text k] (transfer (fromCard t) (fromCard (v "受者")) k)))))]

def ninthTarget (a z : E) : E :=
  let who := text a
  let ok := fun key => fresh who key
  let has := skill a
  let use := fun k => oneAct who k (text z)
  let t := v "九目标"
  let deadHere := keep "本地尸" (f "dead") cardT ((atArea (v "本地尸")).eq z)
  let start := atStart a
  let corpses := keep "尸卡" (f "dead") cardT ((atArea (v "尸卡")).eq start)
  let corpseCount := E.bin .add corpses.size (.cond (moduleIs "HSA") (amount (fromArea start) "密") (.n 0))
  let killer := someOf [both (has "忍者") (le (.n 2) (localPlot t)),has "梦魇",
    every [either (has "杀手") (has "吸血鬼"),(current t).eq (role "关键人物"),le (.n 2) (localPlot t)]]
  let everything := E.fold "九目标" "死请求" live (Death.loss nowId) ((v "死请求").cat (Death.death nowId t))
  let moon := anyOf "预定" eventAt (both ((f "inLoop").has (f "day")) ((dayEvent (v "预定")).eq (event "HSA.E7")))
  let main := someOf [both (has "杀手") (le (.n 4) (localPlot a)),
    every [has "求爱者",le (.n 1) (localPlot a),le (.n 3) (uneasy a)],
    both (has "吸血鬼") (le (.n 2) corpseCount),both (has "梦魇") (le (.n 3) allPlot),
    both (has "狼人") moon,every [has "次元旅者",lastDay,le (variety a) (.n 2)],
    both (has "童谣") (le (.n 4) (variety a))]
  together [
    enabled (ok "杀害") (powers "九目标" (near a z)
      (enabled killer (use "杀害" [text t] (effect (deaths := Death.death nowId t))))),
    enabled (both (has "魔笛手") (ok "尸密"))
      ((use "尸密" [] (effect (adds := noCounts))).cat
        (powers "九目标" deadHere (use "尸密" [text t] (targetBonus (fromCard t) (token "密"))))),
    enabled (every [has "时间旅者",lastDay,le (friendly a) (.n 2),ok "失败"])
      (use "失败" [] (effect (fail := .b true))),
    enabled (every [has "祭品",le (.n 2) (localPlot a),le (.n 2) (uneasy a),ok "全死"])
      (use "全死" [] (effect (deaths := everything))),
    enabled (both (ok "主死") main) (use "主死" [] (effect (deaths := Death.loss nowId)))]
end Rule.Round

