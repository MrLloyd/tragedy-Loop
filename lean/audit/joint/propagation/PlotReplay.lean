import Protagonist.PlotProof
import Protagonist.Propagation

/-! 正向使用演员表和原始标签作存在见证。被测端只收正式 groupedView 经 intake 的授权列。
    每次检查在日历、参数及其他角色尚未填完时直接询问指定主谋的分支。 -/
open Joint Joint.Plot Lean Rule
namespace Audit.PlotReplay

def check (b : Bool) (message : String) : IO Unit := do
  unless b do throw <| IO.userError message

def fixture (name : String) : IO (Json × List Json) := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"audit/joint/fixtures/{name}.json"))
  return (← IO.ofExcept (j.getObjVal? "config"),← IO.ofExcept (j.getObjValAs? (List Json) "labels"))

def advance (s : Machine.State) (labels : List Json) : IO Machine.State := do
  let mut cursor := s
  for l in labels do
    match Protocol.takeStep Round.program cursor l with
    | .ok t => cursor := t
    | .error err => throw <| IO.userError s!"第 {cursor.log.length+1} 步 {Json.compress l} {err}"
  return cursor

def start (c : Json) (labels : List Json) : IO Machine.State := do
  advance (← IO.ofExcept (Flow.beginGame Round.program Round.extra c)) labels

def observe (c : Json) (s : Machine.State) (a : String) (cut : Nat) : IO Query := do
  let j ← IO.ofExcept (Protocol.groupedView Round.program s c a (a == "joint") cut)
  let req := (j.setObjVal! "audience" (toJson a)).setObjVal! "authorized" (toJson (a == "joint"))
  let .accepted q ← IO.ofExcept (intake req) | throw <| IO.userError "正式投影未受理"
  return q

def audiences := ["0","1","2","joint"]

def here (q : Query) := q.seed.board.map Prod.fst

def possible (q : Query) (a : String) (territory : Option String := none) :=
  (Plot.prepare q).keep "FS.R3" ["FS.R6"] (here q) [(a,"主谋")] none territory

def narrow (q : Query) := (here q).filter fun a => possible q a

def slots (q : Query) := (Plot.prepare q).gains.map fun g =>
  (g.prior.cycle,g.prior.day,g.area,g.prior.amount g.area,g.value)

def observeAll (name : String) (c : Json) (s : Machine.State) (verify : Query → IO Unit) :
    IO Unit := do
  for a in audiences do
    let q ← observe c s a s.log.length
    check (exactView q.target s) s!"{name} / {a} 真实末点不相符"
    verify q
    if a == "joint" then
      IO.println s!"{name} 步={s.log.length} 增量={repr (slots q)}"
      (← IO.getStdout).flush

def followExisting : IO Unit := do
  for name in ["spent","same","miss","cross","alternate"] do
    let (c,ls) ← fixture name
    let t ← start c ls
    observeAll name c t fun q => do
      let original := (Joint.Support.inference q).domain
      match name with
      | "spent" =>
        check (slots q == [(1,1,"学校",0,1)] && narrow q == here q) "只有一次增量可全走流言"
      | "cross" =>
        check (slots q == [(1,1,"学校",0,1),(2,2,"学校",0,1)] &&
          narrow q == here q) "轮限被误用为局限"
      | "alternate" =>
        check (possible q "大人物" && possible q "大人物" (some "学校") &&
          !possible q "大人物" (some "神社")) "领地须全程固定，未知取并"
        check ((Plot.prepare q).gains.all (·.prior.territory.isNone)) "未知领地不应从秘密表读取"
      | _ =>
        check (slots q == [(1,1,"学校",0,1),(1,2,"学校",1,2)] &&
          narrow q == ["大小姐"]) s!"{name} 主谋须共享"
        if name == "miss" then
          check (original.contains ("主谋","职员") && !possible q "职员") "旧逐表稳定反例失效"
          check ((Plot.prepare q).keep "FS.R3" ["FS.R4"] (here q) [("大小姐","主谋")])
            "跨日可重复使用同一主谋"
        let earlier ← observe c t q.audience 34
        check (q.extendsOld earlier && possible earlier "职员") "不能以未来反馈排除前缀"

def choose (args : List String) := toJson (Protocol.Wire.pick ["J"] (.choice "能力" args))
def use (a z : String) : List Json :=
  [choose [a,"密",if a == "FS.R6" then "" else z,z]] ++ List.replicate 4 (toJson Protocol.Wire.auto)

def hand (seat : String) (ls : List (String × String)) :=
  toJson (Protocol.Wire.pick [seat] (.play (ls.map (·.1,1)) (ls.map Prod.snd)))

def card (a role area : String) :=
  Json.mkObj [("name",toJson a),("origin",toJson area),("sources",.arr #[]),
    ("role",if a == "模仿犯" then Json.null else Json.mkObj [("front",toJson role),("back",.null)])]

def medical (extra : List Json := []) (opts : Json := Json.mkObj []) :=
  let ev := Json.mkObj [("day",toJson 1),("title",.str "自杀"),("event",.str "FS.E5"),
    ("actor",.str "男学生"),("note",.str ""),("secret",.str "")]
  let entries := [card "医生" "主谋" "医院",card "护士" "杀手" "医院",card "职员" "传谣人" "都市",
    card "男学生" "关键人物" "学校"] ++ extra
  Json.mkObj [("m",.str "FS"),("seats",toJson 4),("talk",toJson 0),("special",.str ""),
    ("loops",toJson 2),("days",toJson 1),("calendar",toJson [ev]),("d",toJson 0),
    ("title",.str ""),("y",.str "FS.R3"),("x",toJson ["FS.R6"]),
    ("roster",toJson entries),("extra",opts)]

def opening (c : Json) (plotAt : String := "护士") (friend : Bool := false) : IO Machine.State := do
  let (_,ls) ← fixture "same"
  let plays := [hand "J" [("不安+1","男学生"),("禁止友好","学校"),("密谋+2",plotAt)],
    if friend then hand "0" [("友好+2","医生")] else hand "0" [("不安+1","男学生")],
    hand "1" [("友好+1","学校")],hand "2" [("友好+1","神社")]]
  -- 删除 d=1 的商议选择，d=0 由自动标签推进。
  start c (ls.take 2 ++ [toJson Protocol.Wire.auto] ++ (ls.drop 3).take 9 ++
    plays ++ (ls.drop 16).take 16)

def backward (q : Query) (forced : Bool) : IO Unit := do
  let gs := (Plot.prepare q).gains
  let p := Choice.mk (some "医生") none none true
  let r := supports p gs
  check (gs.length == 2 && (narrow q).mergeSort == ["医生","护士"].mergeSort)
    "只有医院活者可独立充主谋"
  check (!(Plot.prepare q).keep "FS.R3" ["FS.R4"] (here q) [("医生","主谋")])
    "无流言时同一天单主谋不能连用"
  check (!(Plot.prepare q).keep "FS.R2" ["FS.R6"] (here q) []) "无主谋时一轮只有一流言"
  let labels := r.edges.map Edge.source
  if forced then
    check (labels == [.master "医生",.rumour]) "后项强迫流言，前项须反删流言"
  else
    check (labels == [.rumour,.master "医生",.master "医生",.rumour]) "同终点不同次序都需支持"
    check (r.edges.all fun e =>
      if e.source == .rumour then !e.after.rumour else e.after.available.isEmpty) "耗次未写入"

def hospital : IO Unit := do
  let c := medical
  let startFive ← opening c
  let first ← advance startFive (use "医生" "医院")
  let t ← advance first (use "FS.R6" "医院")
  let reversed ← advance startFive (use "FS.R6" "医院" ++ use "医生" "医院")
  observeAll "同日同区" c t fun q => do
    check (exactView q.target reversed) "两条不同原始标签要有相同授权投影"
    backward q false
    let prior ← observe c first q.audience first.log.length
    check (possible prior "职员" && q.extendsOld prior && !possible q "职员") "逐增量共同支持"
  let shrine ← advance first (use "FS.R6" "神社")
  observeAll "后到空神社" c shrine fun q => backward q true
  let saturated ← opening c "医院"
  let a ← advance saturated (use "医生" "医院")
  let b ← advance a (use "FS.R6" "医院")
  observeAll "满格静默" c b fun q => do
    check (exactView q.target a && slots q == [(1,1,"医院",2,3)] && narrow q == here q)
      "隐性用次不能从无增量反推"
  let rejected := Protocol.takeStep Round.program b (choose ["FS.R6","密","","神社"])
  check (rejected.toOption.isNone) "静默仍须耗真实用次"

def copyCase : IO Unit := do
  let c := medical [card "模仿犯" "" "都市"] (Json.mkObj [("copy",.str "医生")])
  let t ← advance (← opening c)
    (use "医生" "医院" ++ use "模仿犯" "都市" ++ use "FS.R6" "神社")
  observeAll "三处增量" c t fun q => do
    let test := fun copy => (Plot.prepare q).keep "FS.R3" ["FS.R6"] (here q) [("医生","主谋")] copy none
    check (test none && test (some "医生") && !(test (some "护士")))
      "复制对象未知时取并，有证不能复制主谋时排除"

def friendCase : IO Unit := do
  let c := medical
  let s ← opening c "护士" true
  let f := Protocol.Wire.pick ["J"] (.choice "友好" ["医生","1","医院","","护士","1"])
  let t ← advance s ([toJson f] ++ List.replicate 6 (toJson Protocol.Wire.auto) ++
    use "医生" "医院" ++ use "FS.R6" "神社")
  observeAll "⑤医生友好后" c t fun q => do
    check (Joint.Support.gainsOf q).isEmpty "旧守卫应在友好声明时退出"
    backward q true

def forcedOnly (s : Machine.State) : IO Machine.State := do
  let .some n ← IO.ofExcept (Machine.normalize Round.program s) | throw <| IO.userError "已结束"
  let [a] := n.labels | throw <| IO.userError "预期唯一强制选项"
  let w ← IO.ofExcept (Protocol.wireOf n a)
  advance s [toJson w]

def delayed : IO Unit := do
  let c := (medical [] (Json.mkObj [("day",toJson 1)])).setObjVal! "roster"
    (toJson [card "转校生" "主谋" "学校",card "护士" "杀手" "医院",
      card "职员" "传谣人" "都市",card "男学生" "关键人物" "学校"])
  let t ← advance (← opening c) (use "转校生" "学校" ++ use "FS.R6" "神社")
  observeAll "①登场" c t fun q => do
    let names := here q ++ ["转校生"]
    check (!(here q).contains "转校生" &&
      (Plot.prepare q).keep "FS.R3" ["FS.R6"] names [("转校生","主谋")])
      "不能用轮初没有转校生否认指定日已登场"
  let (base,ls) ← fixture "cross"
  let cards := [card "大小姐" "传谣人" "学校",card "医生" "关键人物" "医院",
    card "护士" "杀手" "医院",card "神灵" "主谋" "神社"]
  let c := (base.setObjVal! "roster" (toJson cards)).setObjVal! "extra" (Json.mkObj [("loop",toJson 2)])
  let s ← start c (ls.take 32)
  check ((Protocol.takeStep Round.program s (choose ["神灵","密","神社","神社"])).toOption.isNone)
    "神灵第一轮不能出手"
  let t ← advance s ((ls.drop 32).take 74 ++ use "神灵" "神社" ++ use "FS.R6" "都市")
  observeAll "第二轮登场" c t fun q => do
    let ctx := Plot.prepare q
    let p := Choice.mk (some "神灵") none none true
    check (!(here q).contains "神灵" &&
      ctx.keep "FS.R3" ["FS.R6"] (here q ++ ["神灵"]) [("神灵","主谋")] &&
      (supports p ctx.gains).edges.map Edge.source == [.rumour,.master "神灵",.rumour])
      "神灵未到时无资格，后轮神社可用"

def attachedOrigin : IO Unit := do
  let (base,ls) ← fixture "same"
  let cards := [card "大小姐" "平民" "学校",card "医生" "关键人物" "医院",
    card "护士" "杀手" "医院",card "职员" "传谣人" "都市",card "UP主" "主谋" "远方"]
  let c := base.setObjVal! "roster" (toJson cards)
  let s ← start c (ls.take 32 ++ use "FS.R6" "学校" ++ (ls.drop 37).take 24)
  -- 唯一少年少女在九参数处选，附着完成后另有一次“九完成后”。
  let t ← advance (← forcedOnly s)
    ([toJson Protocol.Wire.auto] ++ (ls.drop 62).take 28 ++ use "UP主" "医院")
  observeAll "附牌活卡原点" c t fun q => do
    let ctx := Plot.prepare q
    let p := Choice.mk (some "UP主") none none true
    check (possible q "UP主" &&
      (supports p ctx.gains).edges.map Edge.source == [.rumour,.master "UP主"])
      "UP主在远方，第二日可从附牌者所在医院发动，首日不可"

def treeTransfer : IO Unit := do
  let c := medical
  let cs := [card "御神木" "杀手" "神社",card "医生" "主谋" "医院",
    card "巫女" "关键人物" "神社",card "男学生" "传谣人" "学校"]
  let c := c.setObjVal! "roster" (toJson cs)
  let (_,ls) ← fixture "same"
  let plays := [hand "J" [("不安+1","男学生"),("禁止友好","学校"),("密谋+2","御神木")],
    hand "0" [("友好+1","都市")],hand "1" [("友好+1","学校")],hand "2" [("友好+1","神社")]]
  let s ← start c (ls.take 2 ++ [toJson Protocol.Wire.auto] ++ (ls.drop 3).take 9 ++
    plays ++ (ls.drop 16).take 12)
  let t ← advance (← forcedOnly s) (List.replicate 3 (toJson Protocol.Wire.auto))
  observeAll "御神木实密转移" c t fun q => do
    check ((Plot.prepare q).gains.isEmpty && q.target.all fun v =>
      v.msgs.any fun m => m.1 == "盘面" &&
        (panelRows m.2).contains ["实物","巫女","密","=","1"] &&
        (panelRows m.2).contains ["实物","御神木","密","=","1"])
      "同批卡上转移不能占版图密额度"

def run (args : List String) : IO Unit := do
  if args.isEmpty || args.contains "existing" then followExisting
  if args.isEmpty || args.contains "hospital" then hospital
  if args.isEmpty || args.contains "copy" then copyCase
  if args.isEmpty || args.contains "friend" then friendCase
  if args.isEmpty || args.contains "tree" then treeTransfer
  if args.isEmpty || args.contains "attached" then attachedOrigin
  if args.isEmpty || args.contains "delayed" then delayed

end Audit.PlotReplay

def main (args : List String) : IO Unit := Audit.PlotReplay.run args
