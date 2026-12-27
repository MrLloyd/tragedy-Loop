import Rules.Round
open Rule Lean
namespace FriendlyTest

def require (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)
def txt := V.key "文本"
def card := V.key "卡"
def seat := V.key "席"
def role := V.key "身份"
def area := V.key "区域"
def seq := V.many .seq
def texts (xs : List String) := seq Casting.textT (xs.map txt)
def option (name : String) (xs : List String := []) := (txt name).pair (texts xs)
def use (a i : String) (args : List String := []) (later := "") :=
  option "友好" ([a,i,"医院",later] ++ args)
def delta (a k : String) (n : Nat) := V.pair (.pair (.key "位置" a) (.key "种类" k)) (.n n)
def list (v : V) : IO (List V) := do
  let .many .seq _ xs := v | throw (IO.userError s!"非序列 {repr v}")
  return xs
def value (s : Machine.State) (k : String) := IO.ofExcept (need k (s.now.lookup k))
def change (s : Machine.State) (k : String) (u : V) := {s with now := overwrite s.now k u}
def here (s : Machine.State) (k : String) : Machine.State := {s with pc := .live (.run ⟨k,[]⟩) []}
def board (s : Machine.State) (moduleName : String) (xs : List (String × String))
    (tokens : List V) (meter := 0) : Machine.State :=
  let q := [("phase",txt "6"),("m",.key "模组" moduleName),("leader",.just (seat "0")),
    ("loop",.n 2),("day",.n 1),("meter",.just (.n meter)),
    ("roster",seq Casting.castT (xs.map fun (a,r) => .pair (card a)
      (.pair (.just (.pair (role r) (.null Casting.roleT))) (.pair (.just (area "医院")) (seq Casting.sourceT []))))),
    ("loc",seq Deal.locT (xs.map fun (a,_) => .pair (card a) (area "医院"))),
    ("roleMap",seq Casting.ordT (xs.map fun (a,r) => .pair (card a) (.pair (role r) (.null Casting.roleT)))),
    ("tokens",seq Deal.countT tokens)]
  here (q.foldl (fun r (k,u) => change r k u) s) "六友好"
def evalAt (s : Machine.State) (expr : E) :=
  IO.ofExcept (eval Round.program.library (restrict Round.program.schema 200 (Machine.snapshot s)) [] expr)
def query (s : Machine.State) (key : String) (arg : V := .b true) := evalAt s (.call key (.lit arg))
def raw (s : Machine.State) := do list (← query s "G7.第六阶段")
def effective (s : Machine.State) := do list (← query s "G7.有效第六阶段")
def pick (s : Machine.State) (owner : String) (v : V) :=
  IO.ofExcept (Machine.step Round.program s ⟨.pick [owner],[v]⟩)
def auto (s : Machine.State) (dest : String) : IO Machine.State := do
  let mut t := s
  for _ in [:80] do
    let .live (.run frame) _ := t.pc | throw (IO.userError "提前终局")
    if frame.address == dest then return t
    match Machine.step Round.program t ⟨.auto,[]⟩ with
    | .ok u => t := u
    | .error e => throw (IO.userError s!"{frame.address} {e}，预期 {dest}")
  throw (IO.userError s!"未抵达 {dest}")

def scholar (base : Machine.State) : IO Unit := do
  let s := board base "WM" [("学者","平民")] [delta "学者" "友" 3,delta "学者" "护" 1,
    delta "学者" "希" 1,delta "学者" "绝" 1] 31
  let down := use "学者" "1" [] "-1"
  let up := use "学者" "1" [] "1"
  require ((← effective s).contains up && (← raw s).contains down) "学者有独立清筹作用"
  for (u,n) in [(down,30),(up,32)] do
    let t ← auto (← pick s "0" u) "六友好"
    require ((← value t "meter") == .just (.n n)) "学者真实槽"
    require ((← value t "tokens") == seq Deal.countT []) "学者清空实筹"
    require ((← list (← value t "friendUses")).length == 1) "学者完成"
    IO.println s!"学者 31→{n}，全清及记次 {t.log.length} 步"

def refusals (base : Machine.State) : IO Unit := do
  let xs := [("刑警","主谋"),("医生","平民")]
  let tokens := [delta "刑警" "友" 5]
  let own := use "刑警" "2" ["刑警"]
  let other := use "刑警" "2" ["医生"]
  let request := fun s u => pick s "0" u
  let reject := fun s => pick s "J" (option "拒绝")
  let s := board base "FS" xs tokens
  let t ← auto (← reject (← request s own)) "六友好"
  require ((← raw t).contains own && !(← effective t).contains own && (← effective t).contains other) "拒绝后域"
  let t ← auto (← reject (← request t other)) "六友好"
  require (!(← effective t).contains own && !(← effective t).contains other) "交替后重试"
  require ((← list (← value t "friendUses")).isEmpty) "拒绝不得记次"
  let t ← auto (← pick (← request t own) "J" (option "接受")) "六友好"
  require (!(← raw t).contains own && (← list (← value t "tokens")).contains (delta "刑警" "护" 1)) "接受与完成"
  let forced := board base "FS" [("刑警","邪教徒")] tokens
  let t ← auto (← request forced own) "六友好"
  require (!(← effective t).contains own && (← raw t).contains own) "必定拒绝"
  let wm := board base "WM" [("刑警","平民"),("医生","平民")] (tokens ++ [delta "刑警" "绝" 1]) 29
  -- 一次多来源提交的末号可领先历史下标。这里特意使两者不同，检出误用来源号登记的副本。
  let front := change wm "used" (seq .nat [.n 8])
  let ask ← request front own
  let after ← auto ask "六友好"
  let some (.just (.pair (.n ix) _)) := after.now.lookup "friendRejected"
    | throw (IO.userError "遗漏拒绝登记")
  require (ix == ask.log.length && ix != 9) s!"来源号与历史行错位 {ix}，登记行应为 {ask.log.length}"
  require ((← value after "meter") == .just (.n 30) && !(← effective after).contains own &&
    (← raw after).contains own) "多来源后 29→30 即时排除且保留原始域"
  IO.println "来源末号 8 时仍按真实历史行登记拒绝，29→30 立即排除"
  let t ← auto (← request wm own) "六友好"
  require ((← value t "meter") == .just (.n 30) && !(← effective t).contains own) "29→30 后登记"
  let u ← auto (← request t other) "六友好"
  require ((← value u "meter") == .just (.n 31) && !(← effective u).contains own &&
    !(← effective u).contains other) "独立目标拒绝 30→31"
  let w ← auto (← request u own) "六友好"
  require ((← value w "meter") == .just (.n 32) && (← raw w).contains own) "原始重放 31→32"
  IO.println "普通与必定拒绝、交替目标、接受记次、WM 29→30→31→32"

def delegate (base : Machine.State) : IO Unit := do
  let s := board base "FS" [("妹妹","平民"),("医生","主谋")] [delta "妹妹" "友" 5]
  let useOuter := use "妹妹" "1" ["医生","1"]
  let t ← auto (← pick s "0" useOuter) "妹妹内调"
  let u ← auto (← pick t "0" (use "医生" "1" ["妹妹","1"])) "六友好"
  require ((← list (← value u "tokens")).contains (delta "妹妹" "不安" 1)) "内调免阈值及拒绝"
  require ((← list (← value u "friendUses")).length == 2) "外层后完成"
  require (!(← raw u).contains useOuter) "妹妹不能再用"
  IO.println s!"妹妹内调医生，免阈值、免拒绝，两个完成点 {u.log.length} 步"

def inventory : IO (List (String × Nat)) := do
  let .many .seq _ rows := Constants.characters | throw (IO.userError "K 类型")
  let keys := rows.flatMap fun row =>
    match row with
    | .pair (.key _ a) (.pair _ (.pair _ (.pair _ (.pair _ (.many _ _ specs))))) =>
      (List.range specs.length).map (fun n => (a,n+1))
    | _ => []
  let groups := Friendly.parameterGroups.flatMap Prod.fst
  require (keys.length == 46 && groups.length == 46 && keys.all groups.contains) "K 能力有遗漏或重复"
  IO.println "K 37 张角色卡与 46 项参数域一一核对"
  return keys

def member (s : Machine.State) (k : String) (u : V) : IO Bool := do
  return (← list (← value s k)).contains u
def audience (s : Machine.State) (name : String) : Bool :=
  s.log.any fun event => event.messages.any fun m => m.kind == name && m.audience.length == 4
def moved (a z : String) := V.pair (card a) (area z)
def tokenAt (a k : String) (s : Machine.State) : IO Nat := do
  let xs ← list (← value s "tokens")
  for row in xs do
    if let .pair key (.n n) := row then
      if key == V.pair (.key "位置" a) (.key "种类" k) then return n
  return 0
def spent : V := .pair (seat "0") (.pair (.key "牌" "友好+2") (.n 1))
def location (name : String) := V.pair spent (.pair (.key "牌区" name) (.null Deal.placeT))
def substep (s : Machine.State) (a : String) : IO Machine.State := do
  let mut t := s
  for _ in [:80] do
    let .live (.run frame) _ := t.pc | throw (IO.userError "提前终局")
    if frame.address == "六友好" then return t
    let event ← IO.ofExcept (Machine.normalize Round.program t)
    let some normal := event | throw (IO.userError "终局")
    if frame.address == "妹妹内调" then
      t ← pick t "0" (use "医生" "1" ["妹妹","1"])
    else
      let [l] := normal.page 0 1 | throw (IO.userError s!"{a} {frame.address} 空域")
      match Machine.step Round.program t l with
      | .error e => throw (IO.userError s!"{a} {frame.address} {e}")
      | .ok w => t := w
  throw (IO.userError s!"{a} 未返回")

/-- 独立指定输入与预期，无求值端的参数分组引用。 -/
def argCase (a : String) (i : Nat) (t : String) : List String :=
  match a,i with
  | "神灵",1 | "AI",1 | "刑警",1 => ["1"]
  | "局外人",_ | "模仿犯",_ | "手下",_ | "学者",_ | "职员",_
  | "幻想",2 | "军人",2 | "小女孩",1 | "巫女",1 | "医生",2 => []
  | "鉴别员",2 | "异界人",2 => ["媒体人"]
  | "鉴别员",1 => [t,"女学生","不安"]
  | "仙人",1 => ["医院"]
  | "小女孩",2 => ["神社"]
  | "幻想",1 => [t,"神社"]
  | "上位存在",1 => [t,"希"]
  | "妹妹",1 => ["医生","1"]
  | "班长",1 => ["友好+2","1"]
  | "情报商",1 => ["FS.R4"]
  | "教师",1 | "医生",1 => [t,"-1"]
  | _,_ => [t]
def effectOK (s : Machine.State) (a : String) (i : Nat) (t : String) : IO Bool := do
  let f ← tokenAt t "友" s
  let u ← tokenAt t "不安" s
  let p ← tokenAt t "密" s
  match a,i with
  | "局外人",_ | "大人物",_ | "巫女",2 | "教师",2 | "职员",_ | "教主",2 | "鉴别员",2 =>
    return audience s "揭示"
  | "模仿犯",_ => return audience s "同身份"
  | "神灵",1 | "刑警",1 => return audience s "当事人"
  | "神灵",2 => return p == 1
  | "转校生",_ => return p == 1 && f == 1
  | "临时工？",_ => return audience s "揭示" && f == 2
  | "手下",_ => member s "eventBan" (card a)
  | "妹妹",_ => return (← tokenAt a "不安" s) == 1 && (← list (← value s "friendUses")).length == 2
  | "AI",_ => return (← value s "callTitle") == txt "自杀" && (← value s "occurred") == seq .nat []
  | "从者",_ => member s "protection" (card t)
  | "幻想",1 => member s "loc" (moved t "神社")
  | "幻想",2 => member s "loc" (moved a "移除")
  | "仙人",_ => return !(← member s "dead" (card "媒体人")) && (← tokenAt "媒体人" "友" s) == 2
  | "UP主",_ => return u == 3 && f == 1
  | "小女孩",1 => member s "free" (card a)
  | "小女孩",2 => member s "loc" (moved a "神社")
  | "医生",1 | "教师",1 | "男学生",_ | "女学生",_ | "护士",_ | "偶像",1 => return u == 3
  | "医生",2 => member s "free" (card "住院患者")
  | "刑警",2 => return (← tokenAt t "护" s) == 1
  | "军人",1 => return u == 6
  | "军人",2 => return (← value s "soldier") == .b true
  | "异界人",1 => member s "dead" (card t)
  | "异界人",2 => return !(← member s "dead" (card "媒体人"))
  | "鉴别员",1 => return u == 3 && (← tokenAt "女学生" "不安" s) == 1
  | "学者",_ => return (← tokenAt a "友" s) == 0 && (← value s "meter") == .just (.n 1)
  | "教主",1 | "大小姐",1 | "偶像",2 => return f == 1
  | "班长",_ => member s "zones" (location "手中")
  | "情报商",_ => return audience s "声明X" && audience s "公开X"
  | "上位存在",_ => return (← tokenAt t "希" s) == 1
  | "巫女",1 => return (← tokenAt "神社" "密" s) == 1
  | "媒体人",1 => return u == 5
  | "媒体人",2 => return p == 3
  | _,_ => return false
def instanceTest (base : Machine.State) (a : String) (i : Nat) : IO Unit := do
  let z := if a == "巫女" then "神社" else if a == "大小姐" then "都市"
    else if a == "小女孩" then "学校" else "医院"
  let t := if a == "男学生" then "女学生" else "男学生"
  let corpse := (a == "鉴别员" && i == 2) || (a == "异界人" && i == 2) || a == "仙人"
  let extra := if corpse then ["媒体人"] else if a == "鉴别员" then ["女学生"]
    else if a == "妹妹" || a == "AI" then ["医生"] else []
  let actors := [a,t] ++ extra
  let s := board base (if a == "学者" then "WM" else "FS") (actors.map (·,"平民"))
    [delta a "友" 6,delta t "不安" 4,delta t "密" 2,delta "神社" "密" 2]
  let fixture := [("inLoop",seq .nat [.n 1]),("territory",.just (area "医院")),
    ("free",seq Casting.cardT (if a == "小女孩" && i == 2 then [card a] else [])),
    ("extra.limit",.just (.n 2)),("zones",seq Deal.entryT [location "已用"]),
    ("loc",seq Deal.locT (actors.map (moved · z))),
    ("dead",seq Casting.cardT (if corpse then [card "媒体人"] else []))]
  let s := fixture.foldl (fun s (k,v) => change s k v) s
  let later := if a == "仙人" then "媒体人" else if a == "学者" then "1" else ""
  let label := option "友好" ([a,toString i,z,later] ++ argCase a i t)
  let .ok start := Machine.step Round.program s ⟨.pick ["0"],[label]⟩
    | throw (IO.userError s!"声明不在域 {repr label}")
  let endState ← substep start a
  require (← effectOK endState a i t) s!"未得预期效果 {a} {i}"
  require ((← list (← value endState "friendUses")).length == (if a == "妹妹" then 2 else 1))
    s!"完成错误 {a} {i}"
  let expected := match a with
    | "妹妹" => 17
    | "AI" => 15
    | "学者" | "仙人" => 14
    | "UP主" | "情报商" => 12
    | _ => 7
  require (endState.log.length == expected) s!"{a} 完成步数 {endState.log.length} ≠ {expected}"
  IO.println s!"K.{a}/{i} {endState.log.length} 步"
  (← IO.getStdout).flush

def traits (s : Machine.State) : IO Unit := do
  let ninja := board s "MZ" [("职员","忍者"),("神灵","主谋"),("班长","平民")] [delta "职员" "友" 3]
  let ninja := change ninja "loc" (seq Deal.locT [.pair (card "职员") (area "医院")])
  let ask ← pick ninja "0" (use "职员" "1")
  let fake ← auto (← pick ask "J" (option "接受")) "忍者替换"
  require ((← evalAt fake Friendly.ninjaMenu) == seq Round.optionT
    [option "揭示" ["忍者"],option "揭示" ["主谋"]]) "忍者可报未登场的制作身份，不能报平民或未入剧本的身份"
  let back ← auto (← pick fake "J" (option "揭示" ["主谋"])) "六友好"
  require (back.log.length == 12 && audience back "揭示") "忍者替换提交完成"
  let start := board s "WM" [("职员","巫师")] [delta "职员" "友" 3] 30
  let t ← auto (← pick start "0" (use "职员" "1")) "友好巫师升槽"
  require ((← query t "G7.有效巫师") == seq Round.optionT [option "放弃"]) "30 后巫师纯升槽"
  let u ← auto (← pick t "0" (option "加槽")) "六友好"
  require ((← value u "meter") == .just (.n 31)) "原始巫师加槽"
  let start := board s "AHR" [("刑警","提线木偶")] [delta "刑警" "友" 5]
  let t ← pick start "0" (use "刑警" "2" ["刑警"])
  let u ← auto (← pick t "J" (option "接受")) "六友好"
  require ((← value u "world") == .b true && (← tokenAt "刑警" "护" u) == 0 &&
    !(← member u "dead" (card "刑警"))) "提线木偶先获护，耗护挡死仍登记世界移动"
  let start := board s "AHR" [("从者","童谣"),("医生","平民")] [delta "从者" "友" 4]
  let t ← pick start "0" (use "从者" "1" ["医生"])
  let u ← auto (← pick t "J" (option "接受")) "六友好"
  require ((← member u "dead" (card "从者")) && !(← member u "dead" (card "医生"))) "先保护再童谣"
  let start := board s "AHR" [("职员","爱丽丝"),("医生","平民")] [delta "职员" "友" 4] 2
  let u ← auto (← pick start "0" (use "职员" "1")) "六友好"
  require ((← tokenAt "医生" "希" u) == 1 && (← list (← value u "friendMarks")).length == 1) "爱丽丝同区"
  IO.println "巫师原始与有效域，提线木偶、童谣替死与爱丽丝完成触发"

/-- AHR.I12 的目标来自本次友好的所有段。每项通过真实声明、选择和完成口核对。 -/
def chorus (s : Machine.State) : IO Unit := do
  let start := fun a => board s "AHR" [(a,"童谣"),("医生","平民"),("男学生","平民")] [delta a "友" 5]
  let accept := fun t a => do pick (← pick t "0" (use a "1" ["医生"])) "J" (option "接受")
  let up := change (start "UP主") "attached" (seq Deal.placeT [.key "位置" "医生"])
  let transfer ← auto (← accept up "UP主") "转附"
  for move in [true,false] do
    let choice := if move then option "转附" ["男学生"] else option "放弃"
    let atEnd ← auto (← pick transfer "0" choice) "友好完成"
    require ((← value transfer "activeUse") == (← value atEnd "activeUse")) "后选不能回写初始声明"
    let u ← auto atEnd "六友好"
    require ((← member u "dead" (card "医生")) && (← member u "dead" (card "男学生")) == move &&
      (← list (← value u "followTargets")).isEmpty) "UP主移交双方和放弃分支"
  let hermit := change (change (change (start "仙人") "extra.limit" (.just (.n 2)))
    "dead" (seq Casting.cardT [card "医生",card "男学生"])) "loc"
    (seq Deal.locT [moved "仙人" "医院",moved "医生" "医院",moved "男学生" "神社"])
  let t ← pick hermit "0" (use "仙人" "1" ["神社"] "医生")
  let choose ← auto (← pick t "J" (option "接受")) "友好复活"
  let alive ← auto (← pick choose "0" (option "复活" ["男学生"])) "友好完成"
  require (!(← member alive "dead" (card "男学生")) && (← tokenAt "男学生" "友" alive) == 2 &&
    (← member alive "dead" (card "医生"))) "仙人先复活补选实卡并加友"
  let u ← auto alive "六友好"
  require ((← member u "dead" (card "男学生")) && !(← member u "dead" (card "仙人"))) "童谣杀复活者"
  let virtual := change (board s "HSA" [("仙人","平民")] [delta "仙人" "友" 5,delta "医院" "密" 1])
    "extra.limit" (.just (.n 2))
  let done ← auto (← pick virtual "0" (use "仙人" "1" ["医院"] "医院#1")) "友好完成"
  require ((← tokenAt "医院" "密" done) == 0 && (← list (← value done "followTargets")).isEmpty &&
    (← value done "tokens") == seq Deal.countT [delta "仙人" "友" 5]) "HSA 复活虚尸无角色承接"
  let sis := board s "AHR" [("妹妹","平民"),("媒体人","童谣"),("职员","平民")] [delta "妹妹" "友" 5]
  let inner ← auto (← pick sis "0" (use "妹妹" "1" ["媒体人","1"])) "妹妹内调"
  let u ← auto (← pick inner "0" (use "媒体人" "1" ["职员"])) "六友好"
  require ((← value u "dead") == seq Casting.cardT [card "职员"] &&
    (← list (← value u "friendUses")).length == 2) "妹妹委托后只由内层杀本帧目标"
  let ai := fun name code extras => change (change (start "AI") "tokens"
      (seq Deal.countT (delta "AI" "友" 5 :: extras))) "calendar"
    (seq Casting.dayT [.pair (.n 1) (.pair (txt name) (.pair (txt "")
      (.pair (.key "事件" code) (.pair (.key "当事人" "医生") (txt "")))))])
  let call := fun t => do
    let request ← pick t "0" (use "AI" "1" ["1"])
    auto (← pick request "J" (option "接受")) "七段"
  let event := fun t xs => pick t "0" (option "事件参数" (["0"] ++ xs ++ [";"]))
  let offered ← call (ai "空想事件" "AHR.E7" [])
  let first ← auto (← event offered ["次元歪曲"]) "七段/2"
  let second ← auto (← event first ["医生","放弃"]) "七段/3"
  let t ← auto (← event second ["男学生"]) "友好完成"
  require ((← member t "followTargets" (card "医生")) && (← member t "followTargets" (card "男学生")) &&
    (← list (← value t "dead")).isEmpty) "AI 调用嵌套事件应合并两段指定目标"
  let u ← auto t "六友好"
  require ((← member u "dead" (card "医生")) && (← member u "dead" (card "男学生")) &&
    (← list (← value u "occurred")).isEmpty) "童谣在调用完成时处理指定集"
  let granted ← call (ai "冲动杀人" "AHR.E1" [delta "医生" "护" 1])
  let t ← auto (← event granted ["医生"]) "友好完成"
  require (!(← member t "dead" (card "医生")) && (← tokenAt "医生" "护" t) == 0) "首段耗护"
  let u ← auto t "六友好"
  require (← member u "dead" (card "医生")) "存活的指定对象仍受童谣"
  let whole ← call (ai "医院事故" "AHR.E2" [])
  let u ← auto whole "六友好"
  require ((← list (← value u "dead")).isEmpty) "区域性事件无逐人指定"
  IO.println "AHR 童谣按完整指定集，转附、复活、妹妹内调、AI 嵌套与耗护"

def lock (s : Machine.State) : IO Unit := do
  let contacts := ["巫女","妹妹","刑警","职员","男学生"]
  let start := board s "LL" ([("上位存在","平民"),("医生","关键人物")] ++ contacts.map (·,"平民"))
    [delta "上位存在" "友" 4]
  let row := [("letters",texts ["B","C","A"]),("x",seq Casting.ruleT [.key "规则" "LL.R11"]),
    ("y",.key "规则" "LL.R5"),("沟通",seq Casting.cardT (contacts.map card))]
  let start := row.foldl (fun b (k,v) => change b k v) start
  let t ← auto (← pick start "0" (use "上位存在" "1" ["医生","希"])) "任意步尾"
  require ((← value t "winners") == seq Deal.seatT [seat "0"] && (← tokenAt "医生" "希" t) == 0) "LL.B 抢先锁"
  let s' := change start "tokens" (seq Deal.countT [delta "上位存在" "友" 4,delta "医生" "希" 1])
  let t ← auto (← pick s' "0" (use "上位存在" "1" ["医生","希"])) "任意步尾"
  require ((← value t "winners") == seq Deal.seatT [] && (← tokenAt "医生" "希" t) == 2) "LL.B 先压制"
  IO.println "LL.B 第六次沟通先于希望效果，先有希望时压制锁胜"

def exZones (s : Machine.State) : IO Unit := do
  let sites := fun (xs : List String) => seq Deal.placeT (xs.map (V.key "位置"))
  let start := board s "MZ" [("UP主","平民"),("医生","平民"),("男学生","平民")] [delta "UP主" "友" 4]
  let start := change start "attached" (sites ["库存","医生","医生"])
  let t ← auto (← pick start "0" (use "UP主" "1" ["医生"])) "转附"
  let menu ← IO.ofExcept (Machine.enabled Round.program t)
  let transfer := option "转附" ["男学生"]
  require (menu.map (·.values) == [[option "放弃"],[transfer]]) "转附不公开编号或重复目标"
  let refused ← pick t "0" (option "放弃")
  require ((← value refused "attached") == sites ["库存","医生","医生"]) "放弃保持全部实例"
  let done ← pick t "0" transfer
  let some receipt := done.log.getLast? | throw (IO.userError "缺转附消息")
  for who in ["J","0","1","2"] do
    let choice := (Machine.project who receipt.messages).filter (·.1 == "选择")
    require (choice == if who == "0" then [("选择",["男学生"])] else []) "转附私信"
  let u ← auto done "六友好"
  require ((← value u "attached") == sites ["库存","男学生","医生"]) "转附只移一张且保留库存位置"
  let noneHere := change t "attached" (sites ["库存","男学生","库存"])
  let skip ← IO.ofExcept (Machine.enabled Round.program noneHere)
  require (skip.map (·.values) == [[option "放弃"]]) "无附着没有转附对象"
  require ((← query u "G5.清附着") == sites ["库存","库存","库存"]) "跨轮库存保号"
  let start := board s "HSA" [("幻想","平民"),("男学生","平民")] [delta "幻想" "友" 4]
  let start := change start "attached" (sites ["幻想","男学生","幻想"])
  let t ← auto (← pick start "0" (use "幻想" "2")) "六友好"
  require ((← value t "attached") == sites ["库存","男学生","库存"]) "幻想移除保号"
  let start := board s "FS" [("御神木","平民"),("男学生","平民")] [delta "御神木" "护" 1]
  let opt := option "能力" ["御神木","移交","","御神木","男学生","护"]
  let t ← auto (← pick start "0" opt) "六友好"
  require ((← tokenAt "御神木" "护" t) == 0 && (← tokenAt "男学生" "护" t) == 1 &&
    (← list (← value t "friendUses")).isEmpty) "御神木移交不记友好"
  -- B424、445，双方各自每日一次。阶段五移交后仍剩两枚，阶段六不因无视而禁用。
  for identity in ["主谋","邪教徒"] do
    let loc := seq Deal.locT [V.pair (card "御神木") (area "神社"),V.pair (card "男学生") (area "神社")]
    let s' := change (board s "FS" [("御神木",identity),("男学生","平民")]
      [delta "御神木" "不安" 2,delta "男学生" "不安" 1]) "loc" loc
    let transfer := option "能力" ["御神木","移交","","御神木","男学生","不安"]
    require ((← raw s').contains transfer && (← effective s').contains transfer)
      s!"{identity} 的御神木特性不能被拒绝"
    let u ← auto (← pick s' "0" transfer) "六友好"
    require (!(← raw u).contains transfer && (← tokenAt "御神木" "不安" u) == 1 &&
      (← tokenAt "男学生" "不安" u) == 2 && (← list (← value u "friendUses")).isEmpty &&
      (← value u "friendRejected") == (← value s' "friendRejected") &&
      (← value u "沟通") == (← value s' "沟通")) "只消耗主人公的当日特性次数"
    require ((← raw (change u "day" (.n 2))).contains transfer) "御神木次日恢复"
  IO.println "EX 编号、转附、取下、跨轮库存保留，御神木独立移交"

def policyChoices (s : Machine.State) : IO (List V) := do
  let some normal ← IO.ofExcept (Machine.effective Round.program s Round.policy)
    | throw (IO.userError "无有效菜单")
  let labels := normal.page 0 1000
  return labels.flatMap Machine.Label.values
def reviewed (s : Machine.State) (u : V) :=
  IO.ofExcept (Machine.reviewStep Round.program s Round.policy ⟨.pick ["0"],[u]⟩)
def precision (base : Machine.State) : IO Unit := do
  IO.ofExcept (Machine.inspectPolicy Round.program Round.policy)
  let own := use "刑警" "2" ["刑警"]
  let other := use "刑警" "2" ["学者"]
  let source := board base "WM" [("刑警","平民"),("学者","平民")]
    [delta "刑警" "友" 5,delta "刑警" "绝" 1,delta "学者" "友" 3] 29
  let t ← auto (← reviewed source own) "六友好"
  let down := use "学者" "1" [] "-1"
  let low ← auto (← reviewed t down) "六友好"
  require ((← value low "meter") == .just (.n 29) && (← policyChoices low).contains own)
    "30→29 恢复与学者无关的重试"
  let u ← auto (← reviewed t other) "六友好"
  require ((← value u "meter") == .just (.n 31)) "独立拒绝到 31"
  let high ← auto (← reviewed u down) "六友好"
  require ((← value high "meter") == .just (.n 30)) "学者真实值降至 30"
  let opts ← policyChoices high
  require (!opts.contains own && opts.contains other) "31→30 只恢复目标实筹改变的重试"
  let .error "不在有效域" := Machine.reviewStep Round.program high Round.policy ⟨.pick ["0"],[own]⟩
    | throw (IO.userError "无关重试仍被接受")
  let replay ← auto (← pick high "0" own) "六友好"
  require ((← value replay "meter") == .just (.n 31)) "原始重放应保留"
  let forced := board base "FS" [("刑警","邪教徒"),("学者","平民")] [delta "刑警" "友" 5]
  let regular := board base "FS" [("刑警","主谋"),("学者","平民")] [delta "刑警" "友" 5]
  let a ← auto (← pick forced "0" own) "六友好"
  let b ← auto (← pick (← pick regular "0" own) "J" (option "拒绝")) "六友好"
  require ((← policyChoices a) == (← policyChoices b)) "隐藏无视种类改变有效域"
  let tomorrow := change a "day" (.n 2)
  require ((← policyChoices tomorrow).contains own) "换日串记"
  let otherPhase := change a "phase" (txt "5")
  require ((← effective otherPhase).contains own) "跨阶段串记"
  IO.println "Machine.effective 与 reviewStep，30→29 恢复，31→30 仅恢复实质变更目标，换日与跨阶段隔离"

/-- 首段按 K1–K3 独立列举。实参覆盖同区、异区、本人、死亡、未达限、达限。 -/
def firstArgs (a : String) (i : Nat) (z t d r corpse : String) : List (List String) :=
  let each (xs : List String) := xs.map fun n => [n]
  let both (xs ys : List String) := xs.flatMap fun n => ys.map fun k => [n,k]
  let near := [a,t,d]
  let boards := ["医院","神社","学校","都市"]
  match a,i with
  | "局外人",_ | "模仿犯",_ | "手下",_ | "职员",_ | "学者",_
  | "幻想",2 | "军人",2 | "小女孩",1 | "巫女",1 | "医生",2 => [[]]
  | "AI",_ | "神灵",1 | "刑警",1 => [["1"]]
  | "媒体人",2 | "神灵",2 => each (near ++ [z])
  | "转校生",_ | "偶像",_ | "异界人",1 | "UP主",_ => each [t,d]
  | "护士",_ | "教主",2 | "男学生",_ | "女学生",_ | "教师",2 => each [t]
  | "教主",1 => each [t,r]
  | "鉴别员",2 | "异界人",2 => each [corpse]
  | "鉴别员",1 => [[t,d,"不安"]]
  | "大人物",_ => each [r]
  | "从者",_ | "媒体人",1 => each [t,d,r]
  | "妹妹",_ => [[d,"1"],[d,"2"]]
  | "医生",1 => both [t,d] ["-1","1"]
  | "教师",1 => both [t] ["-1","1"]
  | "上位存在",_ => both near ["希","绝"]
  | "小女孩",2 => each ["都市","神社"]
  | "仙人",_ => each (boards ++ ["远方"])
  | "幻想",1 => both near boards
  | "情报商",_ => each ["FS.R4","FS.R5","FS.R6"]
  | "班长",_ => [["友好+2","1"]]
  | "刑警",2 | "巫女",2 | "军人",1 | "临时工？",_ | "大小姐",_ => each near
  | _,_ => []

def limits : List (String × List (Nat × Bool)) :=
  [("局外人",[(3,false)]),("模仿犯",[(3,false)]),("神灵",[(3,true),(5,false)]),
   ("转校生",[(2,false)]),("临时工？",[(3,true)]),("手下",[(3,false)]),("妹妹",[(5,false)]),
   ("AI",[(3,true)]),("大人物",[(5,true)]),("从者",[(4,true)]),("幻想",[(3,true),(4,false)]),
   ("仙人",[(5,true)]),("UP主",[(3,false)]),("小女孩",[(1,false),(3,true)]),
   ("医生",[(2,false),(3,false)]),("刑警",[(4,true),(5,true)]),("军人",[(2,true),(5,true)]),
   ("异界人",[(4,true),(5,true)]),("鉴别员",[(2,true),(5,true)]),("学者",[(3,false)]),
   ("教主",[(3,false),(4,true)]),("男学生",[(2,false)]),("女学生",[(2,false)]),
   ("班长",[(2,false)]),("情报商",[(5,true)]),("职员",[(3,false)]),("上位存在",[(3,true)]),
   ("巫女",[(3,false),(5,true)]),("大小姐",[(3,false)]),("偶像",[(3,false),(4,false)]),
   ("护士",[(2,false)]),("教师",[(3,false),(4,true)]),("媒体人",[(2,false),(2,false)])]

def domainCase (s : Machine.State) (a : String) (i n : Nat) (limited : Bool) : IO Unit := do
  let z := if a == "巫女" then "神社" else if ["小女孩","大小姐"].contains a then "学校" else "医院"
  let t := if a == "男学生" then "女学生" else "男学生"
  let d := if a == "医生" then "偶像" else "医生"
  let r := if a == "军人" then "刑警" else "军人"
  let corpse := if a == "护士" then "职员" else "护士"
  let roster := [a,t,d,r,corpse].map (·,"平民")
  let stock := fun q => [delta a "友" q,delta t "不安" 3,delta r "不安" 5]
  let base := board s (if a == "学者" then "WM" else "FS") roster (stock n)
  let row := [("dead",seq Casting.cardT [card corpse]),("inLoop",seq .nat [.n 1]),
    ("territory",.just (area "都市")),("zones",seq Deal.entryT [location "已用"]),
    ("loc",seq Deal.locT [moved a z,moved t z,moved d z,moved r "都市",moved corpse z])]
  let base := row.foldl (fun st (k,u) => change st k u) base
  let check := fun st => do
    let options ← raw st
    return options.filter fun v => match v with
      | .pair (.key _ "友好") (.many _ _ (u::j::_)) => u == txt a && j == txt (toString i)
      | _ => false
  let late := if a == "学者" then ["-1","1"] else [if a == "仙人" then corpse else ""]
  let want := (firstArgs a i z t d r corpse).flatMap fun args =>
    late.map fun later => option "友好" ([a,toString i,z,later] ++ args)
  let expect := fun (xs : List V) => !xs.isEmpty && xs.length == want.length && want.all xs.contains
  let actual ← check base
  require (expect actual) s!"{a}/{i} 首段域差异 {repr actual} ≠ {repr want}"
  require (← check (change base "tokens" (seq Deal.countT (stock (n-1))))).isEmpty s!"{a}/{i} 阈值下界"
  let record := fun day phase who => V.pair (.pair (.n 2) (.pair (.n day) (txt phase)))
    (.pair (seat who) (.pair (card a) (.n i)))
  let used := fun item => change base "friendUses" (seq Friendly.recordT [item])
  require (← check (used (record 1 "6" "0"))).isEmpty s!"{a}/{i} 本阶段重复"
  let earlier ← check (used (record 1 "5" "J"))
  require (if limited then earlier.isEmpty else expect earlier) s!"{a}/{i} 跨方轮限"
  IO.println s!"首段 {a}/{i} 实参 {actual.length}，阈值 {n}，共享轮限 {limited}"
  (← IO.getStdout).flush

def domains (s : Machine.State) (keys : List (String × Nat)) (offset : Nat) : IO Unit := do
  let checks := limits.flatMap fun (a,items) => items.zipIdx.map fun ((n,limited),i) => ((a,i+1),n,limited)
  require (checks.length == keys.length && keys.all (checks.map Prod.fst).contains) "手核限次与项号遗漏"
  let mut failures := []
  for ((a,i),n,limited) in checks.drop offset do
    try domainCase s a i n limited
    catch e =>
      IO.println s!"{e}"
      failures := (a,i) :: failures
  require failures.isEmpty s!"首段域、阈值及阶段和轮限未通过 {repr failures}"

/-- 首段为空、实物不足、特别拒绝例外及次数边界。 -/
def edges (s : Machine.State) : IO Unit := do
  for a in ["男学生","班长","刑警","妹妹"] do
    let alone := board s "FS" [(a,"平民")] [delta a "友" 4]
    let alone := if a == "妹妹" then change alone "tokens" (seq Deal.countT [delta a "友" 5]) else alone
    require ((← raw alone) == [option "结束"]) s!"{a} 无首段对象或妹妹自我调用"
  let emptyInner := board s "FS" [("妹妹","平民"),("刑警","主谋")] [delta "妹妹" "友" 5]
  let outer := use "妹妹" "1" ["刑警","1"]
  let u ← auto (← pick emptyInner "0" outer) "六友好"
  require ((← list (← value u "friendUses")).length == 1 && !(← raw u).contains outer)
    "妹妹内层无已发生事件，外层仍完成"
  for a in ["女学生","转校生","偶像"] do
    let noStock := board s "FS" [(a,"平民"),("男学生","平民")] [delta a "友" 3]
    let key := use a "1" ["男学生"]
    let u ← auto (← pick noStock "0" key) "六友好"
    require ((← value u "tokens") == (← value noStock "tokens") && !(← raw u).contains key &&
      (← list (← value u "friendUses")).length == 1) s!"{a} 零实物仍完成，不可凭空置换"
  let app := board s "AHR" [("鉴别员","童谣"),("男学生","平民"),("医生","平民")] [delta "鉴别员" "友" 2]
  let a ← pick app "0" (use "鉴别员" "1" ["男学生","医生",""])
  let u ← auto (← pick a "J" (option "接受")) "六友好"
  require ((← member u "dead" (card "男学生")) && (← member u "dead" (card "医生")))
    "鉴别员无物可移也已指定两人"
  for name in ["局外人","模仿犯","护士"] do
    let q := board s "FS" [(name,"邪教徒"),("男学生","平民")] [delta name "友" 3,delta "男学生" "不安" 2]
    let request := use name "1" (if name == "护士" then ["男学生"] else [])
    if name != "护士" then require (!(← raw (change q "loop" (.n 1))).contains request) "不可在第一轮揭示"
    let u ← auto (← pick q "0" request) "六友好"
    require ((← list (← value u "friendUses")).length == 1 && !(audience u "拒绝")) s!"{name} 不接受拒绝"
  let ai := board s "MZ" [("AI","主谋")] [delta "AI" "友" 3]
  let wrong := seq Casting.dayT [.pair (.n 1) (.pair (txt "无此事件") (.pair (txt "")
    (.pair (.key "事件" "MZ.E3") (.pair (.key "当事人" "AI") (txt "")))))]
  let t ← pick (change ai "calendar" wrong) "0" (use "AI" "1" ["1"])
  let u ← auto (← pick t "J" (option "接受")) "六友好"
  require ((← value u "callTitle") == txt "无此事件" && (← list (← value u "friendUses")).length == 1 &&
    (← list (← value u "occurred")).isEmpty) "AI 公开名无匹配仍完成"
  IO.println "无首步、零实物与次数、妹妹无内层、拒绝例外、AI 公开名未命中"

def grants (s : Machine.State) : IO Unit := do
  let offers := fun q => do
    let rows ← list (← query (change q "phase" (txt "5")) "G7.可声明" (.pair (seat "J") (.null Friendly.keyT)))
    return rows.filterMap fun x => match x with | .pair a _ => some a | _ => none
  for (a,n) in [("医生",2),("上位存在",1)] do
    let low := fun amount hope => board s "AHR" [(a,"平民"),("男学生","平民")]
      ([delta a "友" amount,delta a "绝" 1] ++ if hope then [delta a "希" 1] else [])
    require ((← offers (low (n-1) false)).isEmpty && (← offers (low n true)).isEmpty &&
      !(← offers (low n false)).isEmpty) s!"{a} J 临界值、绝望与希望"
  let both := board s "AHR" [("医生","童谣"),("男学生","平民")] [delta "医生" "友" 2]
  let j ← offers both
  require (j.length == 2 && j.contains (use "医生" "1" ["男学生","-1"]) &&
    j.contains (use "医生" "1" ["男学生","1"])) "J 多个授权只列一次"
  let sides := fun n => board s "AHR" [("职员","童谣")]
    [delta "职员" "友" 3,delta "职员" "不安" n] 1
  require ((← offers (sides 2)).isEmpty && !(← offers (sides 3)).isEmpty &&
    (← raw (sides 2)) == [option "结束"] && (← raw (sides 3)).contains (use "职员" "1"))
    "里世界双侧改看不安"
  let big := change (board s "AHR" [("大人物","布道者"),("医生","平民"),("职员","平民")] [])
    "territory" (.just (area "都市"))
  let origins ← list (← evalAt big (Dusk.origins (Casting.card "大人物")))
  require (origins.contains (area "医院") && origins.contains (area "都市") && origins.length == 2)
    "自身能力原点是实位与领地的并"
  let places := seq Deal.locT [moved "大人物" "医院",moved "医生" "医院",moved "职员" "都市"]
  let source := seq Death.originT [.pair (card "大人物") (.pair (role "布道者") (.pair (.b false) (.b false)))]
  let dying := change (change (change big "loc" places) "dead" (seq Casting.cardT [card "大人物"]))
    "deathOrigins" source
  let sermon ← list (← evalAt dying Dusk.preacherArgs)
  require (sermon.length == 2 && ["职员","医生"].all (fun n =>
    sermon.contains (option "死亡后续" ["J",n,";"]))) "死亡布道者可取两个原点中的活人"
  for who in ["童谣","提线木偶"] do
    let tree := board s "AHR" [("御神木",who)] [delta "御神木" "友" 2]
    let blessing := change tree "tokens" (seq Deal.countT [delta "御神木" "友" 2,delta "御神木" "希" 1])
    let test := Round.ignores (Casting.card "御神木")
    require ((← evalAt tree test) == .b true && (← evalAt blessing test) == .b false)
      "傀儡属无视大类，希望压制全类"
  let ai := board s "FS" [("AI","主谋")] [delta "AI" "友" 2,delta "AI" "希" 1,delta "AI" "绝" 1]
  require ((← query ai "G8.通过" (.pair (card "AI") (area "医院"))) == .b true) "AI 实际四枚达限"
  let low := change ai "tokens" (seq Deal.countT [delta "AI" "友" 2,delta "AI" "绝" 1])
  require ((← query low "G8.通过" (.pair (card "AI") (area "医院"))) == .b false) "AI 绝望不重复计数"
  let actor := moved "仙人" "医院"
  require ((← query s "G8.虚位" (.pair actor (.pair (.b false) (.b true)))) ==
    seq Deal.locT [moved "仙人" "神社"]) "仙人顺时针"
  IO.println "G7 许可联合、有效无视、AHR 里世界、领地、AI 实枚与仙人虚位"

def test (args : List String) : IO Unit := do
  let keys ← inventory
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "样例")
  let s ← IO.ofExcept (Flow.beginGame Round.program Round.extra rows[0]!)
  if args.head? == some "edges" then
    grants s
    edges s
    return
  if args.head? == some "domains" then
    domains s keys ((args[1]?.bind String.toNat?).getD 0)
    return
  if args.head? == some "matrix" then
    let offset := (args[1]?.bind String.toNat?).getD 0
    let mut failed := []
    for (a,i) in keys.drop offset do
      try instanceTest s a i
      catch e =>
        IO.println s!"未过 {a} {i} {e}"
        failed := (a,i) :: failed
    require failed.isEmpty s!"未过项 {repr failed}"
    return
  if args.head? == some "special" then
    traits s
    chorus s
    lock s
    exZones s
    return
  if args.head? == some "precision" then
    precision s
    return
  scholar s
  refusals s
  delegate s

end FriendlyTest
def main := FriendlyTest.test
