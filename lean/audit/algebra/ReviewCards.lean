import Rules.Round

/-! G6 局部代入。预期逐行来自 facts/data/actions 和 G6，不取候选的牌表或效果表。
    每次求值取装配库中的同名公式。合成盘只检子式，可达性另见 ReviewFlow.lean。 -/
namespace CardReview
open Rule

def point := V.key "位置"
def card := V.key "卡"
def doctor := card "医生"
def area := V.key "区域"
def field (s : Snapshot) (k : String) (x : V) : Snapshot := {s with now := overwrite s.now k x}
def seat := V.key "席"
def seq := V.many .seq
def location (z : String) := V.pair doctor (area z)
def piece (who name : String) (n := 1) := V.pair (seat who) (.pair (.key "牌" name) (.n n))
def plain (who name zone : String) (n := 1) :=
  (piece who name n).pair (.pair (.key "牌区" zone) (.null Deal.placeT))
def placed (who name zone : String) (z := "医生") :=
  (piece who name).pair (.pair (.key "牌区" zone) (.just (point z)))
def token (kind : String) (n : Nat) := V.pair (.pair (point "医生") (.key "种类" kind)) (.n n)
def roles (role : String) := seq Casting.ordT [doctor.pair (.pair (.key "身份" role) (.null Casting.roleT))]
def sub (s : Snapshot) (name : String) (arg : V := .b true) : IO V :=
  IO.ofExcept (eval Round.program.library s [] (.call name (.lit arg)))
def check (got want : V) (name : String) : IO Unit := do
  unless got == want do throw (IO.userError s!"{name} 应为 {repr want}，实得 {repr got}")

structure Case where
  owner : String
  kind : String
  dest : String
  move : List V := []
  up : List V := []
  down : List V := []

def cases21 : List Case :=
  [{owner:="J",kind:="横向移动",dest:="手中",move:=[location "神社"]},
   {owner:="J",kind:="竖向移动",dest:="手中",move:=[location "都市"]},
   {owner:="J",kind:="斜向移动",dest:="已用",move:=[location "学校"]},
   {owner:="J",kind:="禁止友好",dest:="手中"},
   {owner:="J",kind:="禁止不安",dest:="手中"},
   {owner:="J",kind:="不安+1",dest:="手中",up:=[token "不安" 1]},
   {owner:="J",kind:="不安-1",dest:="手中",down:=[token "不安" 1]},
   {owner:="J",kind:="密谋+1",dest:="手中",up:=[token "密" 1]},
   {owner:="J",kind:="密谋+2",dest:="已用",up:=[token "密" 2]},
   {owner:="J",kind:="友好+1",dest:="手中",up:=[token "友" 1]},
   {owner:="J",kind:="绝望+1",dest:="已用",up:=[token "绝" 1]},
   {owner:="0",kind:="横向移动",dest:="手中",move:=[location "神社"]},
   {owner:="0",kind:="竖向移动",dest:="手中",move:=[location "都市"]},
   {owner:="0",kind:="禁止移动",dest:="已用"},
   {owner:="0",kind:="禁止密谋",dest:="手中"},
   {owner:="0",kind:="不安+1",dest:="手中",up:=[token "不安" 1]},
   {owner:="0",kind:="不安+2",dest:="已用",up:=[token "不安" 2]},
   {owner:="0",kind:="不安-1",dest:="已用",down:=[token "不安" 1]},
   {owner:="0",kind:="友好+1",dest:="手中",up:=[token "友" 1]},
   {owner:="0",kind:="友好+2",dest:="已用",up:=[token "友" 2]},
   {owner:="0",kind:="希望+1",dest:="除外",up:=[token "希" 1]}]

def compareEffects (s : Snapshot) (name : String) (move up down : List V) : IO Unit := do
  let ignore := seq Deal.placeT []
  check (← sub s "G6.移动") (seq Deal.locT move) (name ++ " 移动")
  check (← sub s "G6.增加" ignore) (seq Deal.countT up) (name ++ " 增加")
  check (← sub s "G6.减少" ignore) (seq Deal.countT down) (name ++ " 减少")

def inside (s : Snapshot) (xs : List V) := field s "zones" (seq Deal.entryT xs)
def single (s : Snapshot) : IO Unit := do
  unless (cases21.map fun x => (x.owner,x.kind)).eraseDups.length == 21 do
    throw (IO.userError "缺检持有方及牌种")
  for c in cases21 do
    let h := c.owner ++ " " ++ c.kind
    let flipped := placed c.owner c.kind "明置"
    let prior := inside s [placed c.owner c.kind "暗置"]
    check (← sub prior "G6.明牌") (seq Deal.shownT []) (h ++ " 暗牌可见")
    check (← sub prior "G6.翻开") (seq Deal.entryT [flipped]) (h ++ " 翻开")
    let after := inside s [flipped]
    compareEffects after h c.move c.up c.down
    check (← sub after "G6.回收") (seq Deal.entryT [plain c.owner c.kind c.dest]) (h ++ " 去向")
  IO.println "两方合计 21 类牌的暗、明、移动、增加、减少、回收逐一通过"

def joint (s : Snapshot) : IO Unit := do
  for (j,h) in [("禁止友好","友好+1"),("禁止友好","友好+2"),("禁止不安","不安+1"),
      ("禁止不安","不安+2"),("禁止不安","不安-1"),("密谋+1","禁止密谋"),
      ("密谋+2","禁止密谋"),("横向移动","禁止移动"),("竖向移动","禁止移动"),
      ("斜向移动","禁止移动")] do
    let pair := inside s [placed "J" j "明置",placed "0" h "明置"]
    compareEffects pair (j ++ " " ++ h) [] [] []
  for (j,h,z) in [("斜向移动","横向移动","都市"),("斜向移动","竖向移动","神社"),
      ("竖向移动","横向移动","学校"),("竖向移动","竖向移动","都市")] do
    let pair := inside s [placed "J" j "明置",placed "0" h "明置"]
    compareEffects pair (j ++ " " ++ h) [location z] [] []
  let hope := inside s [placed "0" "希望+1" "明置" "学校",plain "1" "希望+1" "手中",
    plain "2" "希望+1" "手中"]
  compareEffects hope "版图希望" [] [] []
  check (← sub hope "G6.回收")
    (seq Deal.entryT (["0","1","2"].map fun p => plain p "希望+1" "除外")) "单希零效果仍全除外"
  let despair := inside s [placed "J" "绝望+1" "明置",placed "0" "禁止密谋" "明置"]
  compareEffects despair "禁密不抵消绝望" [] [token "绝" 1] []
  IO.println "十组禁止、四组方向、版图单希全除外、禁密不抵消绝望通过"

def alter (s : Snapshot) (r : Row) := r.foldl (fun a x => field a x.1 x.2) s
def texts (xs : List String) := seq Casting.textT (xs.map (.key "文本"))
def face (name : String) := V.pair (.key "身份" name) (.null Casting.roleT)
def state (s : Snapshot) (name : String) : Machine.State := ⟨s.now,.live (.run ⟨name,[]⟩) [],[]⟩
def on (s : Machine.State) (name : String) : IO Unit := do
  unless s.pc == .live (.run ⟨name,[]⟩) [] do throw (IO.userError ("未抵达 " ++ name))
def read (s : Machine.State) (name : String) := IO.ofExcept (need name (s.now.lookup name))
def auto : Machine.Label := ⟨.auto,[]⟩
def step (s : Machine.State) (i := auto) := IO.ofExcept (Machine.step Round.program s i)
def options (p tag : String) (xs : List String) : Machine.Label :=
  ⟨.pick [p],[.pair (.key "文本" tag) (texts xs)]⟩

def sense (s : Snapshot) : IO Unit := do
  for (m,expected) in [("WM", V.just (.n 4)),("MC",.just (.n 0)),("AHR",.just (.n 0)),("FS",.null .nat)] do
    let r := alter s [("meter",.just (.n 4)),("m",.key "模组" m)]
    check (← sub r "G5.复槽") expected (m ++ " 复槽")
  for (day,n) in [(1,0),(1,1),(2,1),(1,4)] do
    let t := alter s [("m",.key "模组" "WM"),("phase",.key "文本" "1"),("day",.n day),
      ("meter",.just (.n n)),("leader",.just (seat "2"))]
    let q := state t "日初"
    let take := options "2" "感应" ["医生"]
    if day == 1 && n >= 1 then
      if let .ok _ := Machine.step Round.program q (options "1" "感应" ["医生"]) then
        throw (IO.userError "非队长越权感应")
      let u ← step q take
      on u "感应提交"
      let v ← step u
      on v "感应尾"
      let w ← step v
      on w "开始放置"
      check (← read w "tokens") (seq Deal.countT [token "友" 2]) "感应加友两枚"
      let pass ← step q (options "2" "放弃" [])
      on pass "开始放置"
      check (← read pass "tokens") (seq Deal.countT []) "感应放弃"
    else
      on (← step q) "开始放置"
      if let .ok _ := Machine.step Round.program q take then throw (IO.userError "非首日或槽零仍有感应")
  IO.println "四种复槽、WM 首日槽零/一/四、次日、队长权限及取舍通过"

def targets (s : Snapshot) : IO Unit := do
  let pos := fun xs => seq Deal.placeT ((["医院","神社","都市","学校"] ++ xs).map point)
  for role in ["狼人","预言家","平民"] do
    let b := alter s [("roleMap",seq Casting.ordT [doctor.pair (face role),(card "幻想").pair (face "平民")]),
      ("loc",seq Deal.locT [location "医院",(card "幻想").pair (area "神社")])]
    check (← sub b "G6.落点" (seat "J")) (pos (if role == "平民" then ["医生"] else [])) ("J-"++role)
    for (ban,whereAt,hide) in [(false,"医生",false),(true,"库存",false),(true,"医生",true)] do
      let h := alter b [("banAttachment",.b ban),("attached",seq Deal.placeT [point whereAt])]
      for p in ["0","1","2"] do
        check (← sub h "G6.落点" (seat p)) (pos (if hide then [] else ["医生"])) ("H-"++role++whereAt)
  IO.println "J 对狼人与预言家、全席幻想、三主角禁置读取当前附着通过"

def special (s : Snapshot) : IO Unit := do
  let fantasy := card "幻想"
  for r in ["平民","时间旅者","次元旅者"] do
    for (z,n) in [("医院",2),("神社",1)] do
      let p := alter s [("loc",seq Deal.locT [fantasy.pair (area z)]),
        ("roleMap",seq Casting.ordT [fantasy.pair (face r)])]
      let gain := ((point "幻想").pair (.key "种类" "友")).pair (.n n)
      for ban in [z,"幻想"] do
        let q := inside p [placed "0" "友好+2" "明置" "医院",placed "1" "友好+1" "明置" "神社",
          placed "J" "禁止友好" "明置" ban]
        check (← sub q "G6.增加" (seq Deal.placeT []))
          (seq Deal.countT (if ban==z || r=="平民" then [] else [gain])) (r++z++ban)
  let cult := face "邪教徒"
  let b := alter s [("loc",seq Deal.locT [(card "大人物").pair (area "都市"),location "学校"]),
    ("roleMap",seq Casting.ordT [(card "大人物").pair cult,doctor.pair cult]),("territory",.just (area "学校"))]
  let q := inside b [placed "0" "禁止密谋" "明置" "都市",placed "1" "禁止密谋" "明置" "学校"]
  let .many _ _ choices ← sub q "G6.邪教标签" | throw (IO.userError "邪教徒标签类型")
  let expect := ["放弃","都市","学校"].flatMap fun g => ["放弃","学校"].map fun d =>
    let one := fun a z => [a,z] ++ (if z=="放弃" then [] else [z]) ++ [";"]
    texts (one "大人物" g ++ one "医生" d)
  unless choices.length == 6 && expect.all choices.contains do throw (IO.userError "邪教徒逐项选址")
  IO.println "两位旅者与普通人对两地禁友、两邪教徒实位及领地 3×2 积通过"

def event (s : Snapshot) (m y key title actor : String) (crew : List (String × String × String))
    (tokens : List (String × String × Nat)) : Snapshot :=
  let t := V.key "文本"
  let roster := crew.filter fun (a,_,_) => a != "临时工？"
  alter s [
    ("phase", t "7"),("day",.n 1),("leader",.just (seat "0")),("m",.key "模组" m),("y",.key "规则" y),
    ("x",seq Casting.ruleT []),
    ("roster",seq Casting.castT (roster.map fun (a,r,z) => (card a).pair
      (.pair (.just (face r)) (.pair (.just (area z)) (seq Casting.sourceT []))))),
    ("loc",seq Deal.locT (crew.map fun (a,_,z) => (card a).pair (area z))),
    ("roleMap",seq Casting.ordT (crew.map fun (a,r,_) => (card a).pair (face r))),
    ("tokens",seq Deal.countT (tokens.map fun (a,k,n) => ((point a).pair (.key "种类" k)).pair (.n n))),
    ("calendar",seq Casting.dayT [.pair (.n 1) ((t title).pair ((t "").pair
      (.pair (.key "事件" key) (.pair (.key "当事人" actor) (t "")))))])]
def commit (s : Snapshot) : IO Machine.State := do
  step (← step (← step (state s "七事件")))
def twins (s : Snapshot) : IO Unit := do
  let people := ["临时工","临时工？"]
  let t := event s "MZ" "MZ.R2" "MZ.E2" "伪装自杀" "临时工"
    (people.map fun a => (a,"平民","都市")) (people.map fun a => (a,"不安",5))
  let prior := field t "attached" (seq Deal.placeT [point "库存"])
  for p in [prior,field prior "loc" (seq Deal.locT (people.reverse.map fun a => (card a).pair (area "都市")))] do
    let after ← commit p
    check (← read after "attached") (seq Deal.placeT (("库存"::people).map point)) "两轨先原卡后衍生"
    check (← read after "banAttachment") (.b true) "伪装自杀禁置"
    check (← read after "dead") (seq Casting.cardT []) "伪装自杀无死亡"
    check (← sub (Machine.snapshot after) "G6.落点" (seat "1"))
      (seq Deal.placeT (["医院","神社","都市","学校"].map point)) "新附着均不可放置"
  IO.println "临时工两轨伪装自杀，逆转所在表仍保留库存序号，依次附原体与衍生卡通过"

def deathNotice (q : Machine.State) (seat : String) : List (List String) :=
  q.log.filterMap fun row =>
    let kinds := (Machine.project seat row.messages).map Prod.fst
    let subset := kinds.filter fun k => ["主人公死亡","失败"].contains k
    if subset.isEmpty then none else some subset
def marks (s : Snapshot) : IO Unit := do
  let t := event s "LL" "LL.R1" "LL.E3" "医院事故" "医生"
    [("医生","关键人物","医院"),("护士","平民","医院")]
    [("医生","不安",4),("医院","密",2)]
  let roster := ["女学生","男学生","刑警"]
  let p := alter t [("死亡",seq Casting.cardT ((roster ++ ["医生"]).map card))]
  let u ← commit p
  let ids := roster ++ ["医生","护士"]
  let .many _ _ history ← read u "死亡" | throw (IO.userError "死亡标志")
  unless history.length == ids.length && (ids.map card).all history.contains do
    throw (IO.userError "LL 旧标志并入本批死亡，已有医生不可重计")
  check (← read u "demands") (texts ["主人公死亡"]) "医院事故第一提交"
  let mut q := u
  let mut seen := []
  while q.pc != (state t "奖励").pc do
    let .live (.run f) _ := q.pc | throw (IO.userError "提前终局")
    if seen.contains f.address then throw (IO.userError "死时重复入口")
    seen := f.address :: seen
    q ← step q
  check (← read q "demands") (texts ["主人公死亡","失败"]) "死时失败仍须登记"
  let some entry := u.log.getLast? | throw (IO.userError "缺少死亡提交")
  for who in ["J","0","1","2"] do
    let msgs := Machine.project who entry.messages
    unless msgs.head? == some ("同时",["盘面","主人公死亡"]) &&
        msgs.map Prod.fst == ["同时","盘面","主人公死亡"] do
      throw (IO.userError s!"{who} 同批死亡分组")
    unless deathNotice q who == [["主人公死亡"]] do
      throw (IO.userError s!"{who} 死时通告顺序 {repr (deathNotice q who)}")
  for n in [4,5] do
    let day := alter t [("phase",.key "文本" "8"),("letters",texts ["B","C","A"]),
      ("死亡",seq Casting.cardT ((ids.take n).map card)), ("x",seq Casting.ruleT [.key "规则" "LL.R10"])]
    let w ← step (state day "交替")
    on w (if n == 4 then "九强制" else "九步尾")
    check (← read w "winners") (seq Deal.seatT (if n == 5 then [seat "2"] else [])) "LL.A 锁胜"
  IO.println "LL 死亡并集与 A 的四/五界、主死后死时失败只登记且轮末不补报通过"

def grant (s : Snapshot) (h d : Bool) (name : String) : IO Unit :=
  do check (← sub s "G6.授予") (.pair (.b h) (.b d)) name

def gifts (s : Snapshot) : IO Unit := do
  for (modname,rule) in [("BTX+","BTX+.R13"),("LL","LL.R12"),("AHR","AHR.R11")] do
    for i in [1,2,3,4] do
      let t := alter s [("m",.key "模组" modname),("x",seq Casting.ruleT [.key "规则" rule]),
        ("loop",.n i),("loops",.n 4)]
      grant t (i==4) (i==2 || i==4 || (modname=="AHR" && i==1)) s!"{rule} 第 {i} 轮"
  let fragment := alter s [("roleMap",roles "因果残片"),("prevLoc",seq Deal.locT [location "医院"]),
    ("prevTokens",seq Deal.countT [token "友" 1,token "希" 1])]
  grant fragment false false "前轮不存在"
  let f := field fragment "hasPrev" (.b true)
  grant f true false "前轮存活且一友一希"
  grant (field f "prevTokens" (seq Deal.countT [token "友" 1])) false false "前轮一友"
  let dead := field f "prevDead" (seq Casting.cardT [doctor])
  grant dead false true "前轮死亡"
  grant (field dead "loc" (seq Deal.locT [])) false false "当前候场"
  for n in [2,3] do
    let t := alter f [("roleMap",roles "叙述者"),("prevMeter",.just (.n n))]
    grant t (n==3) false s!"前轮槽 {n}"
  let both := alter f [("dueGrant",.b true),("m",.key "模组" "AHR"),
    ("loop",.n 2),("loops",.n 2),("x",seq Casting.ruleT [.key "规则" "AHR.R11"])]
  let .many .seq _ entries ← sub both "G6.发牌" | throw (IO.userError "发牌输出类型")
  let homes := (cases21.flatMap fun c => if c.owner == "J" then [plain "J" c.kind "手中"]
    else ["0","1","2"].map fun p => plain p c.kind "手中") ++ [plain "J" "不安+1" "手中" 2]
  unless entries.length == homes.length && homes.all entries.contains do
    throw (IO.userError "多重授予及全体首个编号")
  let .many _ _ notices ← sub both "G6.发牌消息" | throw (IO.userError "发牌消息类型")
  let players := ["J","0","1","2"]
  unless notices.length == 8 do throw (IO.userError "四项公开授予、四项私报")
  for p in players do
    let name := if p=="J" then "绝望+1" else "希望+1"
    let publicMsg := (seq Deal.seatT (players.map seat)).pair (.pair (.key "文本" "授予") (texts [p,name,"1"]))
    let mine := entries.flatMap fun e => match e with
      | .pair (.pair (.key _ owner) (.pair (.key _ kind) (.n i))) _ =>
        if owner == p then [kind,toString i] else []
      | _ => []
    let privateMsg := (seq Deal.seatT [seat p]).pair (.pair (.key "文本" "手牌") (texts mine))
    unless notices.contains publicMsg && notices.contains privateMsg do
      throw (IO.userError (p ++ " 的授予或私有手牌错误"))
  check (← sub both "G6.清到期") (.b false) "授牌到期"
  IO.println "授牌三规则四轮、前轮/候场/阈值、同时多来源与 42 个具体实例通过"

def run : IO Unit := do
  let .ok (.arr rows) := Lean.Json.parse (← IO.FS.readFile "tests/configs.json")
    | throw (IO.userError "缺样本")
  let base ← IO.ofExcept (Casting.parse rows[0]!)
  let s := alter ⟨base ++ Flow.seed ++ Round.extra,[],[],[]⟩
    [("roleMap",roles "平民"),("loc",seq Deal.locT [location "医院"])]
  single s
  joint s
  gifts s
  sense s
  targets s
  special s
  twins s
  marks s

end CardReview
def main := CardReview.run
