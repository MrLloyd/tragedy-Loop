import Protagonist.Schedule

/-! 对照侧只用原始制作、Machine.enabled/step、各席正式观察，不读搜索的候选、
    放置证据、匹配函数或结果来产生期望。有限样本不能证明全域等价。 -/
namespace Audit.HistoryCases
open Joint Lean Rule Machine

def check (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

def read (name : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile name))

def ids (a : String) := if a == "joint" then ["0","1","2"] else [a]

def query (j : Json) (s : State) (a : String) : IO Query := do
  let v ← IO.ofExcept (Rule.Protocol.groupedView Round.program s j a (a == "joint") s.log.length)
  let vs ← IO.ofExcept (v.getObjValAs? (List Json) "views")
  let marked := (vs.zip (ids a)).map fun (col,i) => col.setObjVal! "seat" (.str i)
  let wire := ((v.setObjVal! "audience" (.str a)).setObjVal! "authorized" (toJson (a == "joint")))
    |>.setObjVal! "views" (if a == "joint" then toJson marked else toJson vs)
  let .accepted q ← IO.ofExcept (intake wire) | throw (IO.userError s!"期望合法输入 {a}")
  return q

def root (c : Json) := IO.ofExcept (Flow.beginGame Round.program Round.extra c)

def play (s : State) (ls : List Json) : IO State :=
  ls.foldlM (fun t l => IO.ofExcept (Rule.Protocol.takeStep Round.program t l)) s

/-- 层序枚举，不按阶段、消息或命中停止。每个中间长度连同零步都参与差分。 -/
def expand (s : State) (d : Nat) : IO (List State) := do
  let mut all := [s]
  let mut level := [s]
  for _ in [:d] do
    let mut children := []
    for u in level do
      for l in (← IO.ofExcept (enabled Round.program u)) do
        let t ← IO.ofExcept (step Round.program u l)
        children := t :: children
    level := children
    all := level ++ all
  return all

/- 按本页样本的 F4 单位独立排列。分号只在盘面内分行，回执不排序。 -/
def pairs : List String → List (List String)
  | x::y::tail => [x,y] :: pairs tail
  | [] => []
  | [x] => [[x]]

def packet (m : String × List String) : String × List (List String) :=
  (m.1, match m.1 with
    | "盘面" =>
      let rows := (m.2.splitBy (fun x _ => x != ";")).map fun group =>
        let row := group.dropLast
        if row.head? == some "标志" then row.take 3 ++ (row.drop 3).mergeSort else row
      rows.mergeSort (fun l r => (toJson l).compress ≤ (toJson r).compress)
    | "手牌" | "复原" => (pairs m.2).mergeSort (fun l r => (toJson l).compress ≤ (toJson r).compress)
    | "终局" | "资格" | "同身份" => [m.2.mergeSort]
    | _ => [m.2])

def observation (c : Json) (s : State) (a : String) (edit : Msg → Msg := id) : IO Json := do
  let views ← (ids a).mapM fun who => do
    let hd ← IO.ofExcept (Rule.Protocol.first Round.program s c who)
    let days ← IO.ofExcept (hd.getObjValAs? (List (Nat × String × String)) "calendar")
    let head := hd.setObjVal! "calendar" (toJson (days.mergeSort (fun u v => u.1 ≤ v.1)))
    let some msgs := observe s who s.log.length | throw (IO.userError "正向观察长度")
    return (head, msgs.map (packet ∘ edit))
  let groups := s.log.filterMap fun e =>
    let row := (ids a).map fun who =>
      (e.messages.filter fun m => m.kind == "选择" && m.audience.contains who).length
    if row.sum > 0 then some row else none
  return toJson (views,groups)

def field (j : Json) (name : String) : Json := (j.getObjVal? name).toOption.getD .null
def items (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList

/- 按 script-key.md 独立编码。下述有界样本的来源全为空，或含两张同面异源卡。 -/
def packed (xs : List String) : String :=
  xs.foldl (fun acc x => acc ++ toString x.toList.length ++ ":" ++ x) ""

def symbol (j : Json) : String :=
  match j with
  | .str x => "s" ++ x
  | .num n => "n" ++ toString n
  | _ => "_"

def refKey (j : Json) : String :=
  let record := fun obj (names : List String) => packed (names.map fun k => symbol (field obj k))
  let dates := (items (field j "calendar")).map fun row =>
    record row ["day","title","note","event","actor"]
  let roster := items (field j "roster")
  let bag := fun r =>
    packed (((items (field r "sources")).map fun x => packed ((items x).map symbol)).mergeSort)
  let cards := roster.map fun r =>
    let role := field r "role"
    let values := ((roster.filter (fun x => field x "role" == role)).map bag).filter (· != "")
    packed [record r ["name","origin"],record role ["front","back"],
      if values.eraseDups.length > 1 then bag r else ""]
  packed [record j ["m","seats","talk","special","loops","days","d","y"],
    packed ((items (field j "x")).map symbol),
    record (field j "extra") ["b","t","added","copy","territory","limit","loop","day","y2"],
    packed dates.mergeSort,packed cards.mergeSort]

def difference [BEq α] [Repr α] (name : String) (expected found : List α) : IO Unit := do
  let missing := expected.filter fun x => !found.contains x
  let added := found.filter fun x => !expected.contains x
  unless missing.isEmpty && added.isEmpty do
    throw (IO.userError s!"{name} 漏 {missing.length} 多 {added.length} 首漏 {repr missing.head?} 首多 {repr added.head?}")

def labels (s : State) := s.log.map Event.label

def variant (c : Json) : String :=
  let text := "秘密😀:;/=" ++ String.singleton (Char.ofNat 0) ++ "\n\t𝄞"
  let days := (items (field c "calendar")).map fun j => j.setObjVal! "secret" (.str text)
  let j := (c.setObjVal! "title" (.str text)).setObjVal! "calendar" (toJson days)
  "\n  " ++ j.compress ++ " \t"

def encode (s : String) := s.toList.foldr (fun c n => c.toNat + n * 4294967296) 0

def leader : Rule.Protocol.Wire := .pick ["0","1","2"] (.leader 0)
def opening (ll : Bool) : List Json :=
  let vote : Rule.Protocol.Wire := .pick ["0","1","2"] (.vote false)
  let after : List Rule.Protocol.Wire := if ll then [.draw "ABC",.auto] else [vote]
  ([leader,.auto] ++ after ++ [.auto] : List Rule.Protocol.Wire).map toJson

structure Sample where
  w : String
  c : Json
  levels : List State

def load (w : String) (d : Nat) : IO Sample := do
  let c ← IO.ofExcept (Json.parse w)
  return ⟨w,c,← expand (← root c) d⟩

def observeAll (sample : Sample) (a : String) (want : Json) : IO (List State) := do
  sample.levels.filterM fun s => do return (← observation sample.c s a) == want

def compareFull (name : String) (q : Query) (sample : Sample) (want : List State) (d : Nat)
    (fast : Bool) : IO Unit := do
  let hs ← IO.ofExcept (examine fast q sample.w d)
  for h in hs do
    check (h.writing == sample.w && h.candidate == sample.c) s!"{name} 写法或解码对象改变"
    check (want.contains h.state) s!"{name} 非原始后盘 {repr (labels h.state)}"
    let out := field h.wire "candidate"
    check (h.wire == Json.mkObj [("key",.str (refKey sample.c)),("candidate",out)] &&
      refKey out == refKey sample.c && field out "title" == .str "" &&
      (items (field out "calendar")).all (fun day => field day "secret" == .str ""))
      s!"{name} 私有文字未清除或游戏键改变"
  difference (name ++ " 历史") (want.map (sample.w, labels ·)) (hs.map fun h => (h.writing,labels h.state))
  difference (name ++ " 键") (want.map fun _ => refKey sample.c) (hs.map fun h => gameKey h.candidate)

def publicWords (base : Sample) : IO Unit := do
  let note := " ;=\n😀作答" ++ String.singleton (Char.ofNat 0) ++ "𝄞"
  let ds := (items (field base.c "calendar")).map fun d =>
    (d.setObjVal! "title" (.str "终局")).setObjVal! "note" (.str note)
  let sample ← load (variant (base.c.setObjVal! "calendar" (toJson ds))) 4
  let finalState ← play (← root sample.c) (opening false)
  let expected ← observation sample.c finalState "0"
  let q ← query sample.c finalState "0"
  let wrong ← observeAll base "0" expected
  let want ← observeAll sample "0" expected
  check (refKey sample.c != refKey base.c && want.length == 1 && wrong.isEmpty) "MZ 公开文字未区分"
  for fast in [false,true] do
    compareFull "公开文字不同" q base wrong 4 fast
    compareFull "保留公开文字" q sample want 4 fast
  let body := Hit.wire ⟨sample.w,sample.c,finalState⟩
  let j ← IO.ofExcept (Json.parse body.compress)
  let out := field j "candidate"
  let replayed ← play (← root out) (opening false)
  check (field j "key" == .str (refKey sample.c) && (← observation out replayed "0") == expected)
    "MZ 消息种类同名或特殊字符在输出中丢失"
  IO.println "MZ 单席公开名为终局、说明含零字符，重放相同，初见错字无命中"

/-- 参考端先穷举每条正向边。受测端只把地址固定到同一原串及深度。
    每份初始查询尚差一步就追加两次，中间一次未领取工作。 -/
def incremental (q : Query) (sample : Sample) (want : List State) (d : Nat) : IO Unit := do
  let some root ← IO.ofExcept (begin? q sample.c) | throw (IO.userError "核对初见")
  let first ← query sample.c root q.audience
  let base ← IO.ofExcept (Session.start first 1 [])
  let page := fun depth => Session.Ticket.mk sample.w false depth ⟨.raw,0,[]⟩
  let seen ← IO.ofExcept (base.visit (page (d-1)))
  let mid ← IO.ofExcept (seen.resume (← IO.ofExcept (Session.start q 2 [])))
  let current ← IO.ofExcept (mid.resume (← IO.ofExcept (Session.start q 3 [])))
  check (current.turn == seen.turn && current.prior.contains sample.w) "连续追加丢失地址或旧节点"
  let got ← IO.ofExcept (current.visit (page d))
  let hits := got.saved.filter (fun x => x.state.log.length ≤ d)
  difference "递推逐历史" (want.map (sample.w, labels ·)) (hits.map fun x => (x.writing,x.path))
  difference "递推键" (want.map fun _ => refKey sample.c) (hits.map Hit.key)
  check (hits.all (fun x => want.contains x.state)) "递推后盘"
  let later ← IO.ofExcept (got.resume (← IO.ofExcept (Session.start q 4 [])))
  let checkedAgain ← IO.ofExcept (later.visit (page 0))
  difference "同目标续行" (got.saved.map Hit.path) (checkedAgain.saved.map Hit.path)
  check (checkedAgain.routes.all (fun r => (r.map Prod.fst) == some 3)) "未选择最近同目标切点"

def matrix : IO Unit := do
  let cs ← IO.ofExcept (fromJson? (α := List Json) (← read "tests/configs.json"))
  let names := ["FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"]
  difference "配置" names (← cs.mapM fun c => IO.ofExcept ((field c "m").getStr?))
  check (cs.length == 9) "九配置"
  let zero := "😀:;\n𝄞" ++ String.singleton (Char.ofNat 0)
  check (writing zero.length (encode zero) == zero && writing 0 0 == "") "地址丢失尾零或空串"
  for c in cs do
    let m ← IO.ofExcept ((field c "m").getStr?)
    let begin ← root c
    let steps := opening (m == "LL")
    let finalState ← play begin steps
    let d := steps.length
    let samples ← [c.compress,variant c].mapM (load · d)
    let [base,alt] := samples | throw (IO.userError "写法数量")
    let first ← query c finalState "0"
    let plans ← IO.ofExcept (prepare first.rankedSeed)
    check (!plans.isEmpty) s!"{m} 正式结构表为空"
    if m == "MZ" then publicWords base
    check (base.w != alt.w && refKey base.c == refKey alt.c)
      s!"{m} 私人文字必须异写同键"
    check (writing alt.w.length (encode alt.w) == alt.w) "地址未还原原始串"
    for a in ["0","1","2","joint"] do
      let expected ← observation c finalState a
      let q ← query c finalState a
      let mut count := 0
      for sample in samples do
        let want ← observeAll sample a expected
        incremental q sample want d
        count := count + want.length
        if m == "LL" && a != "joint" then
          let both ← want.mapM fun t => observation sample.c t "joint"
          check (want.length == 2 && both.eraseDups.length == 2)
            s!"LL/{a} 本席相同而其他席私信不同的两次抽取"
        for fast in [false,true] do
          compareFull s!"{m}/{a} fast={fast}" q sample want d fast
      let total := if m == "LL" && a != "joint" then 4 else 2
      check (count == total) s!"{m}/{a} 初盘见证数 {count}"
      IO.println s!"{m}/{a} 深度 {d}，原始前缀 {(samples.map (·.levels.length)).sum}，历史 {count}，键 1，连续追加、同目标、通用及放置检查各自历史漏/多 0/0，键漏/多 0/0"
    if m == "FS" || m == "LL" then
      let q ← query c begin "joint"
      let want ← observation c begin "joint"
      for sample in samples do
        let stops ← observeAll sample "joint" want
        check (stops.length == 1 && (stops.map labels) == [[]]) "空历史不是零步根"
        for fast in [false,true] do compareFull s!"{m} 初见" q sample stops d fast
      IO.println s!"{m} 联合初见零消息，两个原串均保留零步"

def projection (q : Query) (j : Json) (s : State) (d : Nat)
    (want : List State) (name : String) : IO (Nat × Nat) := do
  let slow := forest false q.target s d
  let fast := forest true q.target s d
  for (tag,r) in [("原域",slow),("放置",fast)] do
    check (!r.failed) s!"{name}/{tag} 运行失败"
    difference (name ++ "/" ++ tag ++ " 原路径") (want.map labels) (r.states.map labels)
    for t in r.states do
      check (want.contains t) s!"{name}/{tag} 原标签相同但后盘错误 {repr (labels t)}"
    difference (name ++ "/" ++ tag ++ " 游戏键") (want.map fun _ => refKey j)
      (r.states.map fun _ => gameKey j)
  return (slow.steps,fast.steps)

def resumeAgainst (s : State) (d : Nat) (c : Json) (a : String) (target : State)
    (why : String) : IO (List State × Nat × Nat) := do
  let sample : Sample := ⟨c.compress,c,← expand s d⟩
  let q ← query c target a
  let want ← observeAll sample a (← observation c target a)
  let stats ← projection q c s d want why
  return (want,stats)

def loadPath (name : String) : IO (Json × List Json) := do
  let r ← read s!"audit/joint/fixtures/{name}.json"
  return (← IO.ofExcept (Json.parse (field r "config").compress),items (field r "labels"))

def placement (c : Json) (path : List Json) : IO State := do
  let start ← root c
  let deal ← play start (path.take 4)
  let (tail,_,_) ← resumeAgainst deal 4 c "joint" deal "命中后静默"
  difference "静默尾及原停点" [4,5,6,7,8] (tail.map (·.log.length))
  let base ← play deal ((path.drop 4).take 11)
  let reveal ← play base ((path.drop 15).take 2)
  let (after,raw,filtered) ← resumeAgainst base 2 c "joint" reveal "实牌配对"
  check (!after.isEmpty && filtered < raw) "放置配对未缩减实际分支"
  IO.println s!"FS 第 4–8 步共 {tail.length} 个相容停点，第 15–17 步放置展开 {raw}→{filtered}，原域及放置历史/键双向无差"
  play reveal ((path.drop 17).take 15)

def consumed (c : Json) (path spent : List Json) (common : State) : IO (State × State) := do
  let p ← play common ((path.drop 32).take 6)
  let q ← play common ((spent.drop 32).take 6)
  let (sides,_,_) ← resumeAgainst common 6 c "joint" p "同键两来源"
  check (sides.contains p && sides.contains q && labels p != labels q &&
    p.now.lookup "completed" != q.now.lookup "completed") "同键同观的两条耗次路径"
  let x ← play p ((path.drop 38).take 52)
  let y ← play q (spent.drop 38)
  check ((← observation c x "joint") == (← observation c y "joint")) "异耗在第 90 步前已经可辨"
  return (x,y)

/-- 限定同一原串的两条已抵达续点。两份完整状态共享工作地址，保留各自的限次和日志。 -/
def slices (c : Json) (x y z : State) : IO Unit := do
  let old ← query c y "joint"
  let newer ← query c z "joint"
  check (newer.extendsOld old) "旧目标和新目标的追加方向"
  let init ← IO.ofExcept (Session.start old 1 [])
  let sameKey : List Hit := [⟨c.compress,c,y⟩,⟨c.compress,c,x⟩]
  let ds : Frontier.Deck := {todo := [⟨x,none⟩,⟨y,none⟩]}
  let stored := init.accept sameKey {init.table with decks := [(c.compress,ds)]}
  check (stored.keys.length == 1 && stored.saved.length == 2 &&
    (additions [] sameKey).length == 1) "按键发布改变保存的历史"
  let reset ← IO.ofExcept (stored.resume (← IO.ofExcept (Session.start old 2 [])))
  let (next,reply) ← IO.ofExcept (reset.run 1)
  check (next.turn == stored.turn && next.prior.isEmpty && next.keys == stored.keys &&
    (sameKey.map Hit.path).all (next.saved.map Hit.path).contains &&
    (items (field reply "results")).length == 1) "同目标新版本漏发或漏历史"
  let pending ← IO.ofExcept (next.resume (← IO.ofExcept (Session.start newer 3 [])))
  let pending := {pending with prior := "" :: pending.prior}
  let (failed,miss) ← IO.ofExcept (pending.run 1)
  let (passed,found) ← IO.ofExcept (failed.run 1)
  let (combined,one) ← IO.ofExcept (pending.run 2)
  let out := fun j => items (field j "results")
  check ((out miss).isEmpty && field miss "status" == .str "partial") "有限空批次"
  check (failed.saved.isEmpty && failed.prior.length == 1 && (out found).length == 1) "旧键未失效"
  check (passed.keys == [refKey c] && passed.saved.any (·.state == z)) "未恢复同键"
  check (passed.saved.all (fun h => decide (x.log <+: h.state.log))) "错误延伸已耗支"
  check (passed.saved.map Hit.path == combined.saved.map Hit.path && out one == out found) "分片存在差异"

def alternative : IO Unit := do
  let (c,path) ← loadPath "same"
  let (other,spent) ← loadPath "spent"
  check (c == other && path.length == 92 && spent.length == 90) "异耗输入"
  let (x,y) ← consumed c path spent (← placement c path)
  let z ← play x (path.drop 90)
  let (still,_,_) ← resumeAgainst x 2 c "joint" z "未耗可续"
  let (lost,_,_) ← resumeAgainst y 2 c "joint" z "已耗不能借次"
  check (still.contains z && lost.isEmpty) "同键异耗后续筛选"
  slices c x y z
  IO.println s!"FS 第 32–38 步两来源均保留，第 90 步同目标沿用两条原路径再发一键，92 步已耗支空、未耗支 {still.length} 条，连续 1+1 与一次 2 相同"

def doctorConfig (actor : String) : Json :=
  let card := fun (a z role : String) => Json.mkObj [("name",.str a),("origin",.str z),
    ("role",Json.mkObj [("front",.str role),("back",.null)]),("sources",.arr #[])]
  let day := Json.mkObj [("day",toJson 1),("title",.str "自杀"),("event",.str "FS.E5"),
    ("actor",.str actor),("secret",.str ""),("note",.str "")]
  Json.mkObj [("m",.str "FS"),("seats",toJson 4),("talk",toJson 0),("special",.str ""),
    ("loops",toJson 1),("days",toJson 1),("d",toJson 0),("title",.str ""),("y",.str "FS.R1"),
    ("x",toJson ["FS.R6"]),("roster",toJson [card "职员" "都市" "主谋",card "男学生" "学校" "传谣人",
      card "医生" "医院" "平民",card "住院患者" "医院" "平民"]),
    ("extra",Json.mkObj []),("calendar",toJson [day])]

def autoSteps (n : Nat) : List Rule.Protocol.Wire := List.replicate n .auto

def doctorPath : List Json :=
  let endJ : Rule.Protocol.Wire := .pick ["J"] (.choice "结束" [])
  let cards : List Rule.Protocol.Wire :=
    [.pick ["J"] (.play [("竖向移动",1),("不安+1",1),("横向移动",1)] ["都市","住院患者","神社"]),
     .pick ["0"] (.play [("友好+2",1)] ["医生"]),.pick ["1"] (.play [("友好+1",1)] ["神社"]),
     .pick ["2"] (.play [("友好+1",1)] ["都市"])]
  ([leader] ++ autoSteps 7 ++ [endJ] ++ autoSteps 3 ++ cards ++ autoSteps 16 ++
    [endJ] ++ autoSteps 4).map toJson

def doctorUse (sign : String) : List Json :=
  let act : Rule.Protocol.Wire := .pick ["0"] (.choice "友好" ["医生","1","医院","","住院患者",sign])
  ([act] ++ autoSteps 6).map toJson

def endSix : List Json :=
  [toJson (Rule.Protocol.Wire.pick ["0"] (.choice "结束" [])),toJson Rule.Protocol.Wire.auto]

def valueAt (s : State) (who token : String) : Nat :=
  match s.now.lookup "tokens" with
  | some (.many _ _ xs) => (xs.filterMap fun
      | .pair (.pair (.key _ a) (.key _ k)) (.n n) => if who == a && token == k then some n else none
      | _ => none).sum
  | _ => 0

def counterfactual (sample : Sample) (c : Json) (event : State) (q : Query)
    (title : String) (count : Nat) : IO Unit := do
  let edit : Msg → Msg := fun m =>
    if m == ("事件",["自杀","发生"]) then ("事件",[title,"未发生"]) else m
  let other := {q with target := q.target.map (fun v => {v with msgs := v.msgs.map edit})}
  let expected ← observation c event "joint" edit
  let want ← observeAll sample "joint" expected
  let some s := sample.levels.getLast? | throw (IO.userError "缺少根")
  check (want.length == count && s.log.length == 37) s!"{title} 冲突前提"
  let _ ← projection other sample.c s 9 want s!"医生实收与{title}未发生"
  return ()

def doctor : IO Unit := do
  let patient := doctorConfig "住院患者"
  let boy := doctorConfig "男学生"
  let left ← play (← root patient) doctorPath
  let right ← play (← root boy) doctorPath
  let acted ← play left (doctorUse "1")
  let decreased ← play left (doctorUse "-1")
  let event ← play acted endSix
  check (left.log.length == 37 && acted.log.length == 44 && event.log.length == 46 &&
    refKey patient != refKey boy) "医生路径或两份制作未区分"
  check (valueAt decreased "住院患者" "不安" == 0 &&
    valueAt left "住院患者" "不安" == 1 && valueAt acted "住院患者" "不安" == 2 &&
    valueAt acted "医生" "友" == 2 && left.now.lookup "friendUses" != acted.now.lookup "friendUses")
    "医生增减、实友或登记有误"
  let first ← query patient acted "joint"
  let second ← query patient event "joint"
  check (second.extendsOld first && second.target.all (fun v =>
    v.msgs.getLast? == some ("事件",["自杀","发生"]))) "未收到预期的自杀判定"
  let minus ← play decreased endSix
  check ((← query patient minus "joint").target.all (fun v =>
    v.msgs.getLast? == some ("事件",["自杀","未发生"]))) "医生改减后仍判发生"
  for (c,s) in [(patient,left),(boy,right)] do
    let sample := Sample.mk c.compress c (← expand s 9)
    let early ← observeAll sample "joint" (← observation patient acted "joint")
    let late ← observeAll sample "joint" (← observation patient event "joint")
    let less ← observeAll sample "joint" (← observation patient minus "joint")
    let _ ← projection first c s 9 early "⑥医生实收"
    let _ ← projection second c s 9 late "⑦自杀判定"
    let _ ← projection (← query patient minus "joint") c s 9 less "⑥改为减少后⑦判定"
    let hits := if c == patient then 0 else 1
    counterfactual sample patient event second "失踪" 0
    counterfactual sample patient event second "自杀" hits
    difference "医生停点" [41,42,43,44] (early.map (·.log.length))
    check (early.all (fun t => valueAt t "住院患者" "不安" == 2 &&
      s.now.lookup "friendUses" != t.now.lookup "friendUses") &&
      (if c == patient then late == [event] else late.isEmpty) &&
      !less.isEmpty && less.all (fun t => valueAt t "住院患者" "不安" == 0)) "医生反查筛选"
    let actor := if c == patient then "住院患者" else "男学生"
    IO.println s!"FS 医生① {actor}为当事人，37 后穷举 9 步内 {sample.levels.length} 个前缀。增不安命中 {early.length}，再验发生 {late.length}、未发生 {hits}，改减不安后未发生 {less.length}，错报失踪 0。两模式历史与键无差"

end Audit.HistoryCases

def main (args : List String) : IO Unit := do
  if args.isEmpty || args == ["doctor"] then Audit.HistoryCases.doctor
  if args.isEmpty || args == ["alternative"] then Audit.HistoryCases.alternative
  if args.isEmpty || args == ["matrix"] then Audit.HistoryCases.matrix
  if ![[],["doctor"],["alternative"],["matrix"]].contains args then
    throw (IO.userError "仅接收 doctor、alternative、matrix 或空参数")
