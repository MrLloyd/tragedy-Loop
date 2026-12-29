import Protagonist.Schedule

/-! 仅供离线复验。Python 将正式正向程序的轨迹和独立预期送入本测试。
    合法路径按原始标签重放，局部规则代入另跑，二者都不从求解协议接收。 -/
namespace RuleCases
open Lean Rule Rule.Machine Joint

def ensure (b : Bool) (why : String) : IO Unit := unless b do throw (IO.userError why)

def cut (s : State) (i : Nat) : IO State := do
  let some e := s.log[i-1]? | throw (IO.userError "超出原始前缀")
  return ⟨e.after,e.next,s.log.take i⟩

/-- 求解器只能看到 spec.query 指定的授权列。指定的制作与路径只用作内部有界对照。 -/
def verify (caseName : String) (j : Json) : IO Unit := do
  let c ← IO.ofExcept (j.getObjVal? "config")
  let labels : List Json ← IO.ofExcept (j.getObjValAs? _ "labels")
  let checks : List Json ← IO.ofExcept (j.getObjValAs? _ "checks")
  let root ← IO.ofExcept (Flow.beginGame Round.program Round.extra c)
  let full ← IO.ofExcept (labels.foldlM (Protocol.takeStep Round.program) root)
  ensure (full.log.length == labels.length && !checks.isEmpty) caseName
  for spec in checks do
    let query ← IO.ofExcept (spec.getObjVal? "query")
    let admission ← IO.ofExcept (intake query)
    let start ← IO.ofExcept (spec.getObjValAs? Nat "start")
    let finish ← IO.ofExcept (spec.getObjValAs? Nat "finish")
    let good ← IO.ofExcept (spec.getObjValAs? Bool "present")
    let q ← match admission with
      | .accepted q => pure q
      | .conflict q reason => do
        ensure (!good && caseName == "06-LL-ABC" &&
          reason == "LL 首轮仅一次双射，每席恰得一个字母且各席互异") s!"{caseName} 异常全域冲突"
        IO.println "06-LL-AAC 入口判全域冲突，另从抽签前核对空集"
        pure q
      | .outside => throw (IO.userError s!"{caseName} 输入域外")
    let both ← IO.ofExcept (spec.getObjValAs? Bool "both")
    let count ← IO.ofExcept (spec.getObjValAs? (Option Nat) "count")
    let fromState ← if start == 0 then pure root else cut full start
    let toState ← cut full finish
    ensure (start ≤ finish && q.agrees c root) s!"{caseName} 初见或切点"
    let mut hinted : List State := []
    for fast in (if both then [true,false] else [true]) do
      let r := forest fast q.target fromState (finish-start)
      ensure (!r.failed && r.states.all (exactView q.target)) s!"{caseName} 求值失败或误收"
      if fast then hinted := r.states
      else ensure (hinted == r.states) s!"{caseName} 两种展开的停点序列不一致"
      let ok := if good then r.states.contains toState else r.states.isEmpty
      if let some n := count then
        ensure (r.states.length == n) s!"{caseName} 期望 {n} 停点，实得 {r.states.length}"
      ensure ok s!"{caseName} [{start},{finish}] 提示={fast} 期望保留={good} 命中数={r.states.length}"
      if start == 0 then
        let hits ← IO.ofExcept (examine fast q c.compress finish)
        ensure ((hits.map Hit.state) == r.states) s!"{caseName} 地址入口不一致"
      IO.println s!"{caseName} {start}–{finish} 提示={fast} 停点={r.states.length} 边={r.steps} 排除={r.cuts}"

-- 下一组测试只检查式的局部输入，不声称这些局部替换后的状态是合法制作。
def put (s : State) (xs : Row) : State :=
  {s with now := xs.foldl (fun r (k,v) => overwrite r k v) s.now}

def card := V.key "卡"
def txt := V.key "文本"
def seq := V.many .seq
def tokens (xs : List (String × String × Nat)) :=
  seq Deal.countT (xs.map fun (a,k,n) => .pair (.pair (.key "位置" a) (.key "种类" k)) (.n n))

def scene (s : State) (m k : String) (xs : List (String × String)) :=
  let face := fun u => (V.key "身份" u).pair (.null Casting.roleT)
  let z := V.key "区域" "医院"
  let now := put s [("m",.key "模组" m), ("y",.key "规则" (m++".R1")),
    ("x",seq Casting.ruleT []), ("phase",txt "9"), ("day",.n 1), ("loop",.n 1),
    ("leader",.just (.key "席" "0")), ("meter",.just (.n 0)),
    ("roster",seq Casting.castT (xs.map fun (a,r) => .pair (card a)
      (.pair (.just (face r)) (.pair (.just z) (seq Casting.sourceT []))))),
    ("loc",seq Deal.locT (xs.map fun (a,_) => .pair (card a) z)),
    ("roleMap",seq Casting.ordT (xs.map fun (a,r) => .pair (card a) (face r)))]
  {now with pc := .live (.run ⟨k,[]⟩) []}

def field (s : State) (k : String) : IO V := IO.ofExcept (need k (s.now.lookup k))
def expr (s : State) (e : E) : IO V :=
  IO.ofExcept (eval Round.program.library (restrict Round.program.schema 310 (snapshot s)) [] e)
def advance (s : State) := IO.ofExcept (step Round.program s ⟨.auto,[]⟩)
def requests (a : String) (n : Nat) :=
  V.pack .bag Death.requestTy ((List.range n).map fun i => (V.n i).pair (.just (card a)))

def deathChecks (seed : State) : IO Unit := do
  for guard in [0,1] do
    for n in [1,2] do
      let s := scene seed "FS" "任意提交" [("大小姐","平民"),("从者","平民")]
      let t ← advance (put s [("deathRequests",requests "大小姐" n),
        ("tokens",tokens (if guard == 0 then [] else [("大小姐","护",1)]))])
      ensure ((← field t "dead") == seq Casting.cardT (if n > guard then [card "从者"] else []))
        "FS 护与替死"
  for m in ["BTX","BTX+"] do
    for guard in [false,true] do
      let s := scene seed m "任意提交" [("医生","心上人"),("护士","求爱者")]
      let t ← advance (put s [("deathRequests",requests "医生" 1),
        ("tokens",tokens (if guard then [("医生","护",1)] else []))])
      ensure ((← expr t (Casting.expr "G4.死时增")) ==
        tokens (if guard then [] else [("护士","不安",6)])) s!"{m} 死时增"
  for (m,r,immune) in [("FS","平民",false),("BTX","时间旅者",true)] do
    let s := scene seed m "七事件" [("医生",r)]
    let cal := seq Casting.dayT [.pair (.n 1) ((txt "医院事故").pair ((txt "").pair
      (.pair (.key "事件" (m++".E2")) (.pair (.key "当事人" "医生") (txt "")))))]
    let t ← advance (← advance (← advance (put s [("calendar",cal),("phase",txt "7"),
      ("tokens",tokens [("医院","密",1),("医生","不安",2)])])))
    ensure ((← field t "dead") == seq Casting.cardT (if immune then [] else [card "医生"]))
      s!"{m} 同名医院事故"
  IO.println "局部 FS 护卫及从者、BTX/BTX+ 实死后增六、FS/BTX 医院事故通过"

def flags (seed : State) : IO Unit := do
  for convert in [false,true] do
    for hope in [false,true] do
      for despair in [false,true] do
        let s := scene seed "AHR" "六友好" [("AI","童谣")]
        let marks := [("AI","友",3)] ++ (if hope then [("AI","希",1)] else []) ++
          (if despair then [("AI","绝",1)] else [])
        let t := put s [("x",seq Casting.ruleT (if convert then [.key "规则" "AHR.R6"] else [])),
                        ("tokens",tokens marks)]
        let v ← expr t (.call "G7.无视" (.lit (card "AI")))
        ensure (v == .pair (.b (!hope)) (.pair (.b (!hope && despair && !convert)) (.b (!hope))))
          "AHR 童谣无视并存"
  let mob := scene seed "FS" "六友好" [("医生","暴徒")]
  ensure ((← expr mob (.call "G7.无视" (.lit (card "医生")))) ==
    .pair (.b true) (.pair (.b false) (.b false))) "FS 暴徒空能力"
  IO.println "局部 AHR.R6/实希/实绝 8 组、FS 暴徒特性通过"



def patchExpr (p : Flow.Patch) (key : String) : IO E := do
  let some (_,e) := p.find? (·.1 == key) | throw (IO.userError key)
  return e

/-- 从冻结后的请求开始代入。无原枚时也投转移是反事实输入，不据此扩大可选域。 -/
def competition (seed : State) : IO Unit := do
  let debit := Stock.value (Deal.pos "御神木") (Deal.token "不安") (.n 1)
  let shift := Round.transfer (Deal.pos "御神木") (Deal.pos "护士") (Deal.token "不安")
  let part := fun e => Rule.Joint.sure (Rule.Event.noTexts.pair e)
  let plain ← expr seed (part (Round.effect (removes := debit)))
  let swapped ← expr seed (part shift)
  for n in [0,1,2] do
    for remove in [0,1,2] do
      for move in [0,1] do
        let xs := List.replicate remove plain ++ List.replicate move swapped
        let before := put seed [("jointChoice",seq (Rule.Joint.part Round.jointT) xs),
          ("tokens",tokens (if n == 0 then [] else [("御神木","不安",n)]))]
        let adds ← expr before (← patchExpr Round.forcedAssembly "adds")
        let removes ← expr before (← patchExpr Round.forcedAssembly "removes")
        let actual ← expr (put before [("adds",adds),("removes",removes)]) (Casting.expr "G3.收支")
        let left := n - remove - move
        let gain := min move (n - remove)
        let expected := tokens ((if left == 0 then [] else [("御神木","不安",left)]) ++
          (if gain == 0 then [] else [("护士","不安",gain)]))
        ensure (actual == expected && left + gain == n - remove)
          s!"MC 争扣 {n} {remove} {move}"
  IO.println "局部 MC 争扣 18 组通过"

def dusk (seed : State) : IO Unit := do
  for previous in [false,true] do
    for current in [false,true] do
      let s := scene seed "AHR" "七提交" [("医生","平民")]
      let row ← expr s (Rule.Event.Impact.data {world := .b current})
      let t ← advance (put s [("world",.b previous),("eventBatch",seq Rule.Event.impactT [row])])
      ensure ((← field t "world") == .b (previous || current)) "AHR 移动位"
  for died in [false,true] do
    for failed in [false,true] do
      for separate in [false,true] do
        let s := scene seed "FS" "轮末" [("医生","主谋")]
        let prior := (if died then [txt "主人公死亡"] else []) ++ (if failed then [txt "失败"] else [])
        let t ← advance (put s [("demands",seq Casting.textT prior),
          ("tokens",tokens (if separate then [("医院","密",2)] else []))])
        let published := t.log.any fun e => e.messages.any fun m =>
          m.kind == "失败" && m.audience.contains "0"
        ensure (published == (separate && (!failed || died))) "轮末压报"
  IO.println "局部 AHR 移动位 4 组、轮末压报 8 组通过"

def witness (seed : State) : IO Unit := do
  for shield in ["","医生","护士"] do
    let s := scene seed "WM" "九参数" [("医生","目击者"),("护士","深潜者"),("职员","杀人狂")]
    let ward := if shield.isEmpty then [] else [(shield,"护",1)]
    let t := put s [("meter",.just (.n 2)),("tokens",tokens (("医生","不安",4)::ward)),
      ("loc",seq Deal.locT [(card "医生").pair (.key "区域" "学校"),
        (card "护士").pair (.key "区域" "都市"),(card "职员").pair (.key "区域" "都市")])]
    let u ← advance (← advance t)
    ensure ((← field u "meter") == .just (.n 3)) "WM 目击者强制升槽"
    let .many .seq _ dead ← field u "dead" | throw (IO.userError "WM 死亡列")
    ensure (dead.contains (card "医生") == (shield != "医生") &&
            dead.contains (card "护士") == (shield != "护士")) "WM 护对象"
    let v ← advance u
    ensure ((← field v "meter") == .just (.n (if shield == "护士" then 3 else 4))) "WM 死时升槽"
  IO.println "局部 WM 目击者与深潜者分批升槽 3 组通过"

def zombies (seed : State) : IO Unit := do
  let all := ["医生","护士","男学生","女学生","职员","教师"]
  for n in [5,6] do
    let bodies := all.take n
    let s := scene seed "HSA" "七提交" (bodies.map (·,"平民"))
    let t := put s [("dead",seq Casting.cardT (bodies.map card)), ("eventReal",.b true)]
    let .many .seq _ [.pair _ impact] ← expr t Rule.Event.apocalypse
      | throw (IO.userError "HSA 疯狂之夜分量")
    let u ← advance (put t [("eventBatch",seq Rule.Event.impactT [impact])])
    ensure ((← field u "madNight") == .b (n == 6)) "HSA 丧尸计数"
    let v ← advance (← advance {u with pc := .live (.run ⟨"九参数",[]⟩) []})
    let .many .seq _ demands ← field v "demands" | throw (IO.userError "HSA 延迟")
    ensure (demands.contains (txt "主人公死亡") == (n == 6)) "HSA 日末延迟"
  let s := scene seed "HSA" "九强制" [("UP主","平民"),("女学生","平民")]
  let t := put s [("inLoop",seq .nat [.n 1])]
  let u ← advance (← advance (← advance (← advance t)))
  let l := (txt "强制").pair (seq Casting.textT (["J","女学生",";"].map txt))
  let v ← advance (← IO.ofExcept (step Round.program u ⟨.pick ["J"],[l]⟩))
  ensure ((← field v "attached") == seq Deal.placeT [.key "位置" "女学生"] &&
    (← field v "dead") == seq Casting.cardT []) "HSA 后附不补杀"
  IO.println "局部 HSA 五及六丧尸、UP主后附通过"

def jumpTo (s : State) (k : String) : State := {s with pc := .live (.run ⟨k,[]⟩) []}
def eventDay (k title who : String) :=
  seq Casting.dayT [.pair (.n 1) ((txt title).pair ((txt "").pair
    (.pair (.key "事件" k) (.pair (.key "当事人" who) (txt "")))))]
def location (who zone : String) := (card who).pair (.key "区域" zone)
def chooseEvent (s : State) (args : List String) := do
  let l := (txt "事件参数").pair (seq Casting.textT (args.map txt))
  IO.ofExcept (step Round.program s ⟨.pick [args.head!],[l]⟩)

def hermit (seed : State) : IO Unit := do
  let base := scene seed "FS" "七事件" [("仙人","平民"),("住院患者","平民")]
  for x in [1,2,3] do
    let s := put base [("calendar",eventDay "FS.E2" "医院事故" "仙人"),
      ("phase",txt "7"),("extra.limit",.just (.n x))]
    for n in [0,1,2] do
      let t ← advance (put s [("tokens",tokens [("仙人","不安",n)])])
      ensure ((← field t "eventReal") == .b (n >= x)) "FS 仙人跨轮同 X"
    let active := ((card "仙人").pair (.n 1)).pair ((V.key "区域" "神社").pair
      ((txt "住院患者").pair (seq Casting.textT [txt "医院"])))
    let t := put (jumpTo s "友好复活") [("activeUse",.just active),("phase",txt "6"),
      ("dead",seq Casting.cardT [card "住院患者"]),("tokens",tokens [("住院患者","友",1)])]
    let u ← advance (← advance t)
    ensure ((← field u "tokens") == tokens [("住院患者","友",1+x)] &&
      (← field u "dead") == seq Casting.cardT []) "FS 仙人复活实友"
  IO.println "局部 FS 仙人 X=1,2,3 判定与复活通过"

def bags (seed : State) : IO Unit := do
  let s := scene seed "MZ" "方向" [("幻想","平民")]
  let shown := fun who name z => ((V.key "席" who).pair ((V.key "牌" name).pair (.n 1))).pair
    ((V.key "牌区" "明置").pair (.just (.key "位置" z)))
  for ban in ["医院","神社"] do
    let t := put s [("loc",seq Deal.locT [location "幻想" "神社"]),
      ("x",seq Casting.ruleT [.key "规则" "MZ.R7"]),
      ("zones",seq Deal.entryT [shown "0" "横向移动" "神社",shown "1" "友好+1" "医院",
        shown "J" "禁止友好" ban])]
    let u ← advance (← advance t)
    let expected := if ban == "医院" then "医院" else "神社"
    ensure ((← field u "loc") == seq Deal.locT [location "幻想" expected] &&
      (← expr u (Casting.expr "G6.增加")) == tokens []) "MZ.R7 先方向后增加"
  for m in ["BTX","BTX+"] do
    let a := scene seed m "七调用" [("AI","传谣人")]
    let t ← advance (put a [("callTitle",txt "失踪")])
    let u ← advance (← chooseEvent t ["0","神社",";"])
    ensure ((← field u "loc") == seq Deal.locT [location "AI" "医院"]) "AI 神社禁行"
  IO.println "局部 MZ.R7 两次作用袋、BTX/BTX+ AI 禁行通过"

def hounds (seed : State) : IO Unit := do
  let s := scene seed "WM" "七提交" [("医生","平民")]
  let row ← expr s (Rule.Event.Impact.data {chase := .b true})
  let t ← advance (put s [("eventBatch",seq Rule.Event.impactT [row])])
  ensure ((← field t "hounds") == seq .nat [.n 1]) "WM 写任务"
  for n in [1,2] do
    for happened in [false,true] do
      let u := put (jumpTo t "事件尾") [("day",.n n),
        ("inLoop",seq .nat (if happened then [.n n] else []))]
      let v ← advance (← advance u)
      let .many .seq _ demands ← field v "demands" | throw (IO.userError "WM 延迟任务")
      ensure (demands.contains (txt "主人公死亡") == (happened && n == 2)) "WM 仅后继真实发生"
  IO.println "局部 WM.E5 写任务与事件尾四分支通过"

def tracks (seed : State) : IO Unit := do
  for who in ["无","平民","关键人物"] do
    let guarded := who != "无"
    let links := if guarded then [("从者",who)] else []
    let s := scene seed "MZ" "七事件" ([("临时工","平民"),("临时工？","平民")] ++ links)
    let t ← advance (put s [("calendar",eventDay "MZ.E11" "阴谋活动" "临时工"),
      ("phase",txt "7"),("tokens",tokens [("临时工","密",2),("临时工？","密",3)]),
      ("loc",seq Deal.locT ((["临时工","临时工？"] ++ (if guarded then ["从者"] else [])).map
        (location · "都市"))),("protection",seq Casting.cardT [card "临时工？"])])
    ensure ((← field t "eventActors") == seq Casting.cardT [card "临时工",card "临时工？"]) "MZ 双轨入口"
    let selected ← chooseEvent t ["J","连续杀人",";","J","失踪",";"]
    let acting ← advance (← advance (← advance selected))
    let params ← chooseEvent acting ["J","临时工？",";","J","医院",";"]
    let moved ← advance params
    ensure ((← field moved "dead") == seq Casting.cardT [card (if guarded then "从者" else "临时工？")])
      "MZ 同批实死"
    let .many .seq _ loc ← field moved "loc" | throw (IO.userError "MZ 实移")
    ensure (loc.contains (location "临时工？" "医院") &&
      loc.contains (location "从者" "医院") == guarded) "MZ 同批移动和自动跟随"
    let next ← advance (← advance moved)
    if who == "关键人物" then
      let stopped ← advance (← advance next)
      ensure ((← field stopped "demands") != seq Casting.textT [] &&
        stopped.pc == .live (.run ⟨"七现象",[]⟩) []) "MZ 关键人物中断"
    else
      let result ← advance (← advance next)
      ensure ((← expr result (Stock.amount (Deal.pos "医院") "密")) == .n (if guarded then 1 else 0))
        "MZ 失踪后段实位"
  IO.println "局部 MZ.E11 齐参、一杀一移、替死与中断通过"

def letter (seed : State) : IO Unit := do
  let people := ["临时工","临时工？","从者","大人物","大小姐"]
  let s := scene seed "MC" "七事件" (people.map (·,"平民"))
  let t ← advance (put s [("calendar",eventDay "MC.E5" "可疑信件" "临时工"),
    ("phase",txt "7"),("days",.n 2),("loc",seq Deal.locT (people.map (location · "都市"))),
    ("tokens",tokens [("临时工","不安",3),("临时工？","不安",3)])])
  ensure ((← field t "meter") == .just (.n 1)) "MC 信件发生只加一槽"
  for other in ["大人物","从者","大小姐"] do
    let u ← chooseEvent t ["J","大人物","学校",";","J",other,"学校",";"]
    let l := (txt "跟随").pair (seq Casting.textT [txt "大人物"])
    let v ← if other == "大小姐" then IO.ofExcept (step Round.program u ⟨.pick ["0","1","2"],[l]⟩)
            else advance u
    let .many .seq _ pos ← field v "loc" | throw (IO.userError "MC 实移")
    ensure (pos.contains (location "从者" "学校") && pos.contains (location "大人物" "学校"))
      "MC 信件跟随"
    let w ← advance (← advance (← advance (← advance v)))
    let .many .seq _ locks ← field w "moveLocks" | throw (IO.userError "MC 禁移")
    ensure (locks.contains ((V.n 2).pair (card "大人物")) &&
      locks.contains ((V.n 2).pair (card "从者")) == (other == "从者") &&
      locks.contains ((V.n 2).pair (card "大小姐")) == (other == "大小姐")) "MC 次日禁移"
  IO.println "局部 MC 信件双工两种自动跟随、一种同时选人与次日禁移通过"

def action (args : List String) : Label :=
  ⟨.pick ["J"],[(txt "能力").pair (seq Casting.textT (args.map txt))]⟩

def spent (seed : State) : IO Unit := do
  let s := put (scene seed "MC" "五任意" [("职员","偏执狂")]) [("phase",txt "5")]
  let choose := fun k => action ["职员","偏执狂","医院","职员",k]
  for k in ["密","不安"] do
    let first ← IO.ofExcept (step Round.program s (choose k))
    let committed ← advance first
    ensure ((← field committed "actDone") == seq Round.stampT []) "MC 盘差非登记"
    let done ← advance (← advance (← advance committed))
    let labels ← IO.ofExcept (enabled Round.program done)
    ensure (!labels.contains (choose "密") && !labels.contains (choose "不安")) "MC 同一次数"
  for guarded in [false,true] do
    let links := if guarded then [("从者","平民")] else []
    let u := scene seed "LL" "九任意" ([("大小姐","关键人物"),("职员","杀手")] ++ links)
    let t := put u [("y",.key "规则" "LL.R5"),
      ("x",seq Casting.ruleT [.key "规则" "LL.R11",.key "规则" "LL.R12"]),
      ("letters",seq Casting.textT [txt "A",txt "B",txt "C"]),
      ("tokens",tokens [("大小姐","密",2),("职员","密",4)])]
    let first ← IO.ofExcept (step Round.program t (action ["职员","杀害","医院","大小姐"]))
    let committed ← advance first
    let actual := card (if guarded then "从者" else "大小姐")
    ensure ((← field committed "dead") == seq Casting.cardT [actual] &&
            (← field committed "死亡") == seq Casting.cardT [actual]) "LL 实死和标志"
    let post ← advance (← advance committed)
    ensure (((← field post "demands") == seq Casting.textT []) == guarded) "LL 关键人物要求"
    let next ← advance (← advance (← advance post))
    let labels ← IO.ofExcept (enabled Round.program next)
    ensure (labels.contains (action ["职员","主死","医院"]) == guarded) "LL 杀手第二项"
  IO.println "局部 MC.I5 共次数、LL 杀手替死与中断通过"
end RuleCases

def main : IO Unit := do
  let input ← IO.getStdin
  let mut tested := false
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let j ← IO.ofExcept (Lean.Json.parse line)
    unless tested do
      let c ← IO.ofExcept (j.getObjVal? "config")
      let seed ← IO.ofExcept (Rule.Flow.beginGame Rule.Round.program Rule.Round.extra c)
      RuleCases.deathChecks seed
      RuleCases.flags seed
      RuleCases.competition seed
      RuleCases.dusk seed
      RuleCases.witness seed
      RuleCases.zombies seed
      RuleCases.hermit seed
      RuleCases.bags seed
      RuleCases.hounds seed
      RuleCases.tracks seed
      RuleCases.letter seed
      RuleCases.spent seed
      tested := true
    RuleCases.verify (← IO.ofExcept (j.getObjValAs? String "name")) j
  RuleCases.ensure tested "缺少轨迹"
