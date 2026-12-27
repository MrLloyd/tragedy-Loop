import Rules.EventOccurrence

/-! 九配置 93 项。每行是绑定键、事实名称与不可再分的效果段列。
    宏展开到封闭 E。空域补一个空结果，子事件仅替换段列，不触及发生入口。 -/
namespace Rule.Event
open Casting Deal

def addTo (xs : E) (k : String) (n : Nat) :=
  target xs {adds := Stock.add t k n,previous := .un .just t}
def removeFrom (xs : E) (k : String) (n : Nat) :=
  target xs {removes := Stock.add t k n,previous := .un .just t}
def selfMove := target boards {moves := .cond (live.has actor) (move actor t) noLoc}
def atBoard (z : E) (n : Nat) :=
  E.cond (boards.has z) (Stock.value (fromArea z) (token "密") (.n n)) Stock.noCounts
def areaPlot := Death.areaPlot
def areaImpact (name : String) :=
  let rs := E.call Death.areaEffect.key ((area name).pair (fresh.pair (expr "G10.实参").second))
  fixed {deaths := rs}
def butterfly : E :=
  let k := v "种类"
  flat "所选" neighbors partT (collect "种类" (klist "种类" ["友","不安","密"]) partT
    (selected (fields [text t,text k]) {adds := Stock.value (fromCard t) k (.n 1)}))
def riot :=
  let z := currentZone t
  let dates := both ((klist "区域" ["都市","学校"]).has z) (le (.n 1) (areaPlot z))
  fixed {deaths := kill (keep "所选" live cardT dates)}
def solve :=
  let clear := fun p => ({removes := Stock.value p (token "密") (.n 2)} : Impact)
  (target live (clear (fromCard t))).cat (target boards (clear (fromArea t)))
def reveal (r : E) : Impact :=
  {exposures := one (actor.pair r),messages := Death.announce "揭示" (fields [text actor,text r])}
def confess :=
  let fake := both (live.has actor) (roleIs actor "忍者")
  let declarations := collect "所选" ninjaNames partT
    (Joint.choice (seat "J") (fields [text t]) (reveal t).data)
  E.cond fake declarations
    (fixed (reveal (current actor)))
def delegate (name code : String) (xs : E) :=
  E.cond (empty xs) (.empty .seq partT)
    (one (selected (Death.words [name]) {invoke := .un .just (event code)}))

/-- 子调用的选择项、插入目标和阶段长度从同一组绑定推导。 -/
structure BranchSet where
  source : String
  alternatives : List (String × String × E)
def BranchSet.options (routes : BranchSet) :=
  routes.alternatives.foldr (fun (name,code,xs) rest =>
    (delegate name code xs).cat rest) (E.empty .seq partT)
def plotOptions : BranchSet :=
  ⟨"MZ.E11",[("连续杀人","MZ.E10",other),("失踪","MZ.E5",boards)]⟩
def dreamOptions : BranchSet :=
  ⟨"AHR.E7",[("冲动杀人","AHR.E1",other),("次元歪曲","AHR.E5",live),("遗失物","AHR.E9",neighbors)]⟩
def calls := [plotOptions,dreamOptions].flatMap fun x =>
  x.alternatives.map fun (_,k,_) => (x.source,k)
def callTargets := calls.map Prod.snd
def callSources := calls.map Prod.fst
def letter :=
  let z := v "去向"
  flat "所选" neighbors partT (collect "去向" boards partT
    (selected (fields [text t,text z]) {moves := move t z,previous := .un .just t}))
def rememberMove :=
  let valid := both ((f "eventMoved").has previous) (lt (f "day") (f "days"))
  fixed {lock := .cond valid (one previous) noItems}
def block :=
  let active := both (no called) (boards.has zoneNow)
  fixed {blocked := .cond active (one zoneNow) noAreas,
         messages := .cond active (Death.announce "封锁" (fields [text zoneNow])) noMessages}
def sacrifice :=
  let places := keep "所在版图" boards areaT ((v "所在版图").eq zoneNow)
  (target other (oneDeath t)).cat (target places {adds := atBoard t 1})

def destinations (z : E) := keep "目的区" boards areaT (neg (v "目的区") z)
def routes (people ds : E) :=
  let i := v "路序"
  collect "路序" (.un .range people.size) locT
    ((atIndex people i cardElse).pair (atIndex ds i nowhere))
def isolation :=
  let domain := destinations zoneNow
  let choices := collect "区候选" domain (Joint.part areaT) (Joint.sure (v "区候选"))
  let grid := Joint.product areaT (.bin .replicate other.size choices)
  let ds := Joint.payloads areaT (v "全路线")
  let opts := collect "全路线" grid partT (selected
    (collect "目的" ds textT (text (v "目的"))) {moves := routes other ds})
  E.cond (empty other) skip opts
def apocalypse :=
  let actual := keep "丧尸" (fieldsOf "场上" (f "loc") cardT) cardT (Dusk.zombie (v "丧尸"))
  let plot := E.fold "版图" "伪尸数" boards (.n 0)
    (plus (v "伪尸数") (Stock.amount (fromArea (v "版图")) "密"))
  let count := plus actual.size (.cond ((f "y").eq (rule "HSA.R1")) plot (.n 0))
  -- HSA.E7 在真实发生的时点取数。AI 仍可调用群众事件，但没有发生时点。
  fixed {midnight := both (f "eventReal") (le (.n 6) count)}
def massKill := fixed {deaths := kill (Stock.listAt actorZone)}
def firstMass := fixed {deaths := .cond (f "firstHit") ((Death.loss fresh).cat (kill live)) Death.empty}
def singular :=
  let outside := both (no inner) (f "firstHit")
  let start := Dusk.origin actor
  let inside := every [inner,boards.has start,le (.n 1) (areaPlot start)]
  fixed {deaths := whenLoss (either outside inside),world := no outside}
def movement := Death.words ["放弃","移动"]
def distort :=
  let option := v "移界"
  flat "所选" live partT (collect "移界" movement partT
    (selected (fields [text t,option])
      {adds := Stock.add t "不安" 2,world := option.eq (txt "移动"),previous := .un .just t}))
def chooseProxy := target History.people {agent := .un .just t}
def executeProxy := collect "所选" live partT (Joint.choice agent (fields [text t]) (oneDeath t).data)
def sudden :=
  let z := Dusk.origin actor
  let high := both (boards.has z) (le (.n 2) (areaPlot z))
  fixed {deaths := whenLoss high,adds := .cond high Stock.noCounts (atBoard z 2)}

structure Recipe where
  keys : List String
  title : String
  first : E
  remaining : List E

def recipes : List Recipe :=
  [⟨["FS.E1","BTX.E1","BTX+.E1","MZ.E1","MC.E1","HSA.E1","WM.E1","LL.E1"],
     "不安扩散",addTo live "不安" 2,[addTo rest "密" 1]⟩,
   ⟨["FS.E2","BTX.E2","BTX+.E2","MZ.E4","MC.E4","WM.E2","AHR.E2","LL.E3"],
     "医院事故",areaImpact "医院",[]⟩,
   ⟨["FS.E3","BTX.E3","BTX+.E3","MZ.E5","HSA.E3","WM.E4","LL.E4"],
     "失踪",selfMove,[fixed {adds := .cond (live.has actor) (atBoard (atArea actor) 1) Stock.noCounts}]⟩,
   ⟨["FS.E4","BTX.E4","BTX+.E5","LL.E6"],"散播",removeFrom live "友" 2,[addTo rest "友" 2]⟩,
   ⟨["FS.E5","BTX.E5","BTX+.E7","MZ.E8","MC.E9"],"自杀",fixed (oneDeath actor),[]⟩,
   ⟨["FS.E6","BTX.E7","BTX+.E9","LL.E9"],"谋杀",target other (oneDeath t),[]⟩,
   ⟨["FS.E7","BTX.E8","BTX+.E10"],"远距离杀人",
     target (keep "密杀" live cardT (le (.n 2) (Stock.localPlot (v "密杀")))) (oneDeath t),[]⟩,
   ⟨["BTX.E6","BTX+.E8"],"蝴蝶效应",butterfly,[]⟩,
   ⟨["BTX.E9","BTX+.E11","HSA.E11","WM.E10"],"邪气污染",fixed {adds := atBoard (area "神社") 2},[]⟩,
   ⟨["BTX+.E4","LL.E5"],"希望之光",addTo live "希" 1,[]⟩,
   ⟨["BTX+.E6","AHR.E8","LL.E7"],"绝望之暗",addTo live "绝" 1,[]⟩,
   ⟨["MZ.E2","MC.E2"],"伪装自杀",fixed {attachments := one (fromCard actor),forbid := .b true},[]⟩,
   ⟨["MZ.E3"],"伪造事件",fixed {deaths := whenLoss (both (boards.has (Dusk.origin actor))
     (le (.n 2) (areaPlot (Dusk.origin actor))))},[]⟩,
   ⟨["MZ.E6","WM.E6"],"暴乱",riot,[]⟩,
   ⟨["MZ.E7"],"破局",solve,[]⟩,
   ⟨["MZ.E9","LL.E8"],"自白",confess,[]⟩,
   ⟨["MZ.E10","MC.E10"],"连续杀人",target other (oneDeath t),[]⟩,
   ⟨[plotOptions.source],"阴谋活动",plotOptions.options,[]⟩,
   ⟨["MC.E3"],"前兆",addTo neighbors "不安" 1,[]⟩,
   ⟨["MC.E5"],"可疑信件",letter,[rememberMove]⟩,
   ⟨["MC.E6"],"封锁",block,[]⟩,
   ⟨["MC.E7"],"恐怖袭击",areaImpact "都市",[]⟩,
   ⟨["MC.E8"],"猎奇杀人",target other (oneDeath t),[addTo live "不安" 2,addTo rest "密" 1]⟩,
   ⟨["MC.E11"],"银色子弹",fixed {evening := .b true},[]⟩,
   ⟨["HSA.E2"],"亵渎杀人",sacrifice,[]⟩,
   ⟨["HSA.E4"],"孤守",isolation,[]⟩,
   ⟨["HSA.E5"],"死者默示录",massKill,[fixed {deaths := whenLoss (le (.n 5) (corpses actorZone))}]⟩,
   ⟨["HSA.E6"],"污秽溢出",addTo live "不安" 2,[target boards {adds := atBoard t 1}]⟩,
   ⟨["HSA.E7"],"疯狂之夜",apocalypse,[]⟩,
   ⟨["HSA.E8"],"言灵诅咒",fixed {attachments := one (fromCard actor)},[]⟩,
   ⟨["HSA.E9"],"诅咒活化",fixed {attachments := one (fromArea actorZone)},[]⟩,
   ⟨["HSA.E10","WM.E9"],"送葬",target live (oneDeath t),[]⟩,
   ⟨["WM.E3"],"发现",fixed {meter := .n 1},[]⟩,
   ⟨["WM.E5"],"廷达罗斯之嗅",fixed {chase := .b true},[]⟩,
   ⟨["WM.E7"],"灭绝之火",firstMass,[]⟩,
   ⟨["WM.E8"],"疯狂杀人",target neighbors (oneDeath t),[]⟩,
   ⟨["WM.E11"],"集体自杀",fixed
     {deaths := .cond (le (.n 1) (Stock.localPlot actor)) (kill neighbors) Death.empty},[]⟩,
   ⟨["AHR.E1"],"冲动杀人",target other {deaths := request t,previous := .un .just t},[]⟩,
   ⟨["AHR.E3"],"奇点",singular,[]⟩,
   ⟨["AHR.E4"],"次元断层",collect "移动" movement partT
      (selected (one (v "移动")) {world := (v "移动").eq (txt "移动")}),
      [fixed {deaths := whenLoss (le (.n 3) (variety actor))}]⟩,
   ⟨["AHR.E5"],"次元歪曲",distort,[addTo rest "友" 2]⟩,
   ⟨["AHR.E6"],"次元转换",fixed {world := .b true},[]⟩,
   ⟨[dreamOptions.source],"空想事件",dreamOptions.options,[]⟩,
   ⟨["AHR.E9"],"遗失物",addTo neighbors "密" 1,[selfMove]⟩,
   ⟨["AHR.E10","LL.E10"],"遗言",fixed {deaths := request actor,grant := .b true},[]⟩,
   ⟨["AHR.E11"],"隙间的阳光",addTo live "希" 1,[]⟩,
   ⟨["LL.E2"],"代行者",chooseProxy,[executeProxy]⟩,
   ⟨["LL.E11"],"骤变",sudden,[]⟩]

def Recipe.steps (r : Recipe) := r.first :: r.remaining
def catalogue :=
  recipes.flatMap fun r => r.keys.map fun k => (k,r.title,r.steps.length)
def directoryRow (r : String × String × Nat) : V :=
  let stages := (List.range r.2.2).map fun i => V.pair (.key "事件" r.1) (.n i)
  .pair (.key "事件" r.1) (.many .seq stageT stages)
def plans : Formula :=
  ⟨"G8.段列","索引",eventT,planT,
    lookup "事件段" (.lit (.many .seq (.pair eventT planT) (catalogue.map directoryRow)))
      (v "索引") noPlan⟩

def Recipe.formulae (r : Recipe) : Library :=
  r.steps.zipIdx.map fun (body,i) =>
    ⟨"G8." ++ r.title ++ "/" ++ toString (i+1),"当事序",.nat,rowT,
      Joint.optionalEmpty body idle⟩

def atStage : Formula :=
  let select := recipes.foldr (fun r tail =>
    let alternatives := r.formulae.zipIdx.foldr (fun (b,i) rest =>
      E.cond (ordinal.second.eq (.n i)) (.call b.key slot) rest) skip
    E.cond (test ordinal.first r.keys) alternatives tail) skip
  ⟨"G8.分量","当事序",.nat,rowT,select⟩
def definitions := [atStage,plans,getActors,eligible] ++ recipes.flatMap Recipe.formulae

end Rule.Event
