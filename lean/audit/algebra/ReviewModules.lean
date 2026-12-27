import Rules.Round

/-! 从条文的不等式、角色名和可观察结果给出代入，不把内部执行结果作预期。
    以正式装配的局部盘检查每条边。所有盘都只用于各式代入，不主张它们是制作见证。 -/
namespace ReviewModules
open Rule
def c := V.key "卡"
def z := V.key "区域"
def r := V.key "身份"
def t := V.key "文本"
def seq := V.many .seq
def cards (xs : List String) := seq Casting.cardT (xs.map c)
def texts (xs : List String) := seq Casting.textT (xs.map t)
def stated (a role : String) := (c a).pair (r role)
def roleOf (u : String) := (r u).pair (.null Casting.roleT)
def marked (xs : List (String × String × Nat)) :=
  seq Deal.countT (xs.map fun (a,k,n) => .pair (.pair (.key "位置" a) (.key "种类" k)) (.n n))
def option (k : String) (xs : List String) := (t k).pair (texts xs)
def auto : Machine.Label := ⟨.auto,[]⟩
def ensure (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)
def expect (name : String) (got want : V) : IO Unit :=
  ensure (got == want) s!"{name} 首差，预期 {repr want}，实际 {repr got}"
def see (s : Machine.State) (k : String) := IO.ofExcept (need k (s.now.lookup k))
def check (s : Machine.State) (k : String) (v : V) : IO Unit := do expect k (← see s k) v
def put (s : Machine.State) (items : Row) := {s with
  now := items.foldl (fun row (k,v) => overwrite row k v) s.now}
def pc (key : String) : Control.Cursor := .live (.run ⟨key,[]⟩) []
def step (s : Machine.State) (input := auto) := IO.ofExcept (Machine.step Round.program s input)
def localEval (s : Machine.State) (e : E) :=
  IO.ofExcept (eval Round.program.library (restrict Round.program.schema 310 (Machine.snapshot s)) [] e)
def board (seed : Machine.State) (k m y : String) (xs : List (String × String × String)) :=
  let q := [("phase",t "7"),("m",.key "模组" m),("leader",.just (.key "席" "0")),
    ("y",.key "规则" y),("x",seq Casting.ruleT []),("day",.n 1),
    ("roster",seq Casting.castT (xs.map fun (a,u,o) => (c a).pair
      (.pair (.just (roleOf u)) (.pair (.just (z o)) (seq Casting.sourceT []))))),
    ("loc",seq Deal.locT (xs.map fun (a,_,o) => (c a).pair (z o))),
    ("roleMap",seq Casting.ordT (xs.map fun (a,u,_) => (c a).pair (roleOf u)))]
  {put seed q with pc := pc k}

def friend (seed : Machine.State) : IO Unit := do
  let sx := board seed "轮末" "MZ" "MZ.R2" [("医生","亲友","医院"),("职员","亲友","都市"),("AI","忍者","都市")]
  let reports := [stated "医生" "亲友",stated "医生" "亲友",stated "AI" "亲友"]
  let s := put sx [("dead",cards ["职员"]),("revealed",seq (.pair Casting.cardT Casting.roleT) reports)]
  let q ← step s
  let .many .seq _ xs ← see q "oldFriends" | throw (IO.userError "局揭露史类型")
  ensure (xs.length == 3 && ["医生","职员","AI"].all fun a => xs.contains (c a)) "局揭露史缺项或重复"
  let restored := put q [("dead",cards []),("revealed",seq (.pair Casting.cardT Casting.roleT) [])]
  expect "复原交亲友" (← localEval restored Round.restoredFriends) (cards ["医生","职员"])
  let fresh ← step {restored with pc := pc "轮初强制"}
  let result ← step fresh
  let .many .seq _ stock ← see result "tokens" | throw (IO.userError "亲友盘类型")
  let .many _ _ targets := marked [("职员","友",1),("医生","友",1)] | throw (IO.userError "预期类型")
  ensure (stock.length == 2 && targets.all stock.contains) "公开在场、死亡、冒名错误授友"
  IO.println "FS.I2 轮末、复原、轮初通过"

def ninja (seed : Machine.State) : IO Unit := do
  let s := board seed "七调用" "MZ" "MZ.R1"
    [("AI","忍者","都市"),("神灵","主谋","神社"),("班长","平民","学校"),("模仿犯","主谋","学校")]
  let s := put s [("loc",seq Deal.locT [(c "AI").pair (z "都市"),(c "班长").pair (z "学校")]),
    ("attached",seq Deal.placeT [.key "位置" "班长"]),("callTitle",t "自白")]
  expect "制作域" (← localEval s Deal.ninjaNames) (seq Casting.roleT [r "忍者",r "主谋"])
  let start ← step s
  let labels ← IO.ofExcept (Machine.enabled Round.program start)
  let ask := fun who name => (⟨.pick [who],[option "事件参数" [who,name,";"]]⟩ : Machine.Label)
  ensure (labels.length == 2 && ["忍者","主谋"].all fun name => labels.contains (ask "J" name))
    "自白中把独立替名交给队长，或泄漏未选、平民、临时身份"
  let actual ← step (← step start (ask "J" "主谋"))
  check actual "revealed" (seq (.pair Casting.cardT Casting.roleT) [stated "AI" "主谋"])
  check actual "occurred" (seq .nat [])
  expect "替名不改身份" (← localEval actual (Deal.current (Casting.card "AI"))) (r "忍者")
  IO.println "MZ.I7、E9 制作、当前身份、调用者通过"

def curse (seed : Machine.State) : IO Unit := do
  let q := board seed "轮初任意" "HSA" "HSA.R3" [("神灵","鬼魂","神社"),("转校生","魔女","学校")]
  let s := put q [("x",seq Casting.ruleT [.key "规则" "HSA.R12"]),("loc",seq Deal.locT [])]
  let ask := fun k b => (⟨.pick ["J"],[option k [b]]⟩ : Machine.Label)
  let labels ← IO.ofExcept (Machine.enabled Round.program s)
  ensure (labels.length == 3 && labels.contains (ask "HSA.R3" "神社") &&
    labels.contains (ask "HSA.R12" "学校")) "未登场有初区"
  let a ← step (← step s (ask "HSA.R3" "神社"))
  check a "attached" (seq Deal.placeT [.key "位置" "神社"])
  let far := board seed "轮初任意" "HSA" "HSA.R3" [("UP主","鬼魂","远方")]
  let labels ← IO.ofExcept (Machine.enabled Round.program far)
  ensure (labels.length == 1) "远方不得放置诅咒"
  IO.println "HSA.R3、R12 只按初区选择版图通过"

def plot (seed : Machine.State) : IO Unit := do
  let s := board seed "七段" "LL" "LL.R2"
    [("医生","不安定因子","医院"),("职员","主谋","都市"),("护士","平民","医院")]
  for (base,d,h,yes) in [(1,1,0,true),(2,0,1,false),(2,1,1,true),(0,0,1,false)] do
    let s := put s [("tokens",marked [("都市","密",base),("职员","绝",d),("职员","希",h),
      ("医院","密",base),("护士","绝",d),("护士","希",h)])]
    let sources := Death.originsFor (.lit (cards ["医生"]))
    let expected := (c "医生").pair ((r "不安定因子").pair (.pair (.b yes) (.b false)))
    expect "LL.I1 死时都市" (← localEval s sources) (seq Death.originT [expected])
    let arg := E.pair (Deal.area "医院") (Casting.expr "G10.实参")
    let .many .bag _ req ← localEval s (.call Death.areaEffect.key arg) | throw (IO.userError "死亡袋")
    ensure ((req.any fun x => match x with | .pair _ (.null _) => true | _ => false) == yes)
      "G10 医院主死门槛"
    ensure (req.length == if yes then 3 else if base+d > h then 2 else 0) "G10 同区死亡数量"
  IO.println "LL.R2、I1、E3 同盘修正与阈值通过"

def night (seed : Machine.State) : IO Unit := do
  let start := board seed "七调用" "HSA" "HSA.R1" [("AI","关键人物","都市")]
  let inputs := [("callTitle",t "疯狂之夜"),("tokens",marked [("医院","密",3),("都市","密",3)])]
  let invoked := put start inputs
  let scheduled := put {invoked with pc := pc "七事件"} [("calendar",seq Casting.dayT
    [.pair (.n 1) ((t "疯狂之夜").pair ((t "").pair (.pair (.key "事件" "HSA.E7")
      (.pair (.key "当事人" "都市") (t "")))))])]
  let run := fun s => IO.ofExcept (Machine.replay Round.program s [auto,auto,auto])
  let q ← run scheduled
  check q "madNight" (.b true)
  check q "occurred" (seq .nat [.n 1])
  let s ← run invoked
  check s "occurred" (seq .nat [])
  check s "madNight" (.b false)
  let q ← run (put scheduled [("tokens",marked [("医院","密",3),("都市","密",2)])])
  check q "madNight" (.b false)
  let q ← run (put invoked [("callTitle",t "诅咒活化"),("tokens",marked [])])
  check q "occurred" (seq .nat [])
  check q "attached" (seq Deal.placeT [.key "位置" "都市"])
  IO.println "HSA.E7 真实发生与调用、E9 都市群众调用通过"

def piper (seed : Machine.State) : IO Unit := do
  let label := fun args => (⟨.pick ["J"],[option "能力" (["医生","尸密","医院"] ++ args)]⟩ : Machine.Label)
  let stop : Machine.Label := ⟨.pick ["J"],[option "结束" []]⟩
  let body := label ["护士"]
  let skipPlacement := label []
  for (place,n) in [("学校",3),("医院",2)] do
    let a := board seed "九任意" "AHR" "AHR.R1" [("医生","魔笛手","医院"),("护士","平民",place)]
    let s := put a [("dead",cards ["护士"]),("phase",t "9"),("meter",.just (.n 0)),
       ("tokens",marked [("护士","密",n)])]
    let options ← IO.ofExcept (Machine.enabled Round.program s)
    ensure (options.contains stop && options.contains skipPlacement && options.contains body == (place == "医院"))
      "魔笛手整项不发动、发动但不放置、发动并放置三种情形"
    for request in options.filter (· != stop) do
      let score := n + if request == body then 1 else 0
      let q ← IO.ofExcept (Machine.replay Round.program s (request :: List.replicate 5 auto))
      check q "tokens" (marked [("护士","密",score)])
      check q "demands" (texts (if score ≥ 3 then ["主人公死亡"] else []))
  IO.println "AHR.I13 同区有尸、同区无尸与随后段通过"

def test : IO Unit := do
  let .ok (.arr rows) := Lean.Json.parse (← IO.FS.readFile "tests/configs.json")
    | throw (IO.userError "制作样例")
  let seed ← IO.ofExcept (Flow.beginGame Round.program Round.extra rows[0]!)
  friend seed
  ninja seed
  curse seed
  plot seed
  night seed
  piper seed
end ReviewModules

def main := ReviewModules.test
