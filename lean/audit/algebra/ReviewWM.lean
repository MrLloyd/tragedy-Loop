import Rules.Round

/-! 只在审计中改写指定表达，正式装配与副本走同一 Machine.step。
    交替边即这条局部路径的首边，其提交后状态是阶段 9 入口。 -/
namespace ReviewWM
open Rule

def insist (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)
def seq := V.many .seq
def txt := V.key "文本"
def textList (v : List String) := seq Casting.textT (v.map txt)
def heroes := ["0","1","2"]
def pc (s : String) : Control.Cursor := .live (.run ⟨s,[]⟩) []
def put (s : Machine.State) (xs : Row) := {s with
    now := xs.foldl (fun r (k,v) => overwrite r k v) s.now}
def check (s : Machine.State) (k : String) (expected : V) : IO Unit := do
  let actual ← IO.ofExcept (need k (s.now.lookup k))
  insist (actual == expected) s!"{k} 预期 {repr expected}，实际 {repr actual}"
def auto : Machine.Label := ⟨.auto,[]⟩
def close : Machine.Label := ⟨.pick ["J"],[(txt "结束").pair (textList [])]⟩
def decline : Machine.Label := ⟨.pick heroes,[(txt "放弃").pair (textList [])]⟩

def board (seed : Machine.State) (n d : Nat) : Machine.State :=
  let card := V.key "卡"
  let face := fun a => (V.key "身份" a).pair (.null Casting.roleT)
  let zone := V.key "区域" "医院"
  let cast := [("医生","杀人狂"),("护士","深潜者")]
  let cfg := [("phase",txt "8"),("m",.key "模组" "WM"),("leader",.just (.key "席" "0")),
    ("y",.key "规则" "WM.R3"),("x",seq Casting.ruleT []),("day",.n 1),("days",.n 1),
    ("loop",.n 1),("loops",.n 2),("d",.just (.n d)),("meter",.just (.n n)),
    ("roster",seq Casting.castT (cast.map fun (a,r) => (card a).pair
      (.pair (.just (face r)) (.pair (.just zone) (seq Casting.sourceT []))))),
    ("loc",seq Deal.locT (cast.map fun (a,_) => (card a).pair zone)),
    ("roleMap",seq Casting.ordT (cast.map fun (a,r) => (card a).pair (face r)))]
  {put seed cfg with pc := pc "交替", log := []}

def step (p : Machine.Program) (s : Machine.State) (l := auto) := IO.ofExcept (Machine.step p s l)

def toPoint (p : Machine.Program) (s : Machine.State) (dest : String) : IO Machine.State := do
  let mut q := s
  let mut seen := []
  while q.pc != pc dest do
    let .live (.run fr) _ := q.pc | throw (IO.userError ("提前终止 " ++ dest))
    insist (!seen.contains fr.address) ("日末局部路径重复 " ++ fr.address)
    seen := fr.address :: seen
    q ← step p q
  return q

def hits (s : Machine.State) (k : String) := (s.log.filter (·.next == pc k)).length
def msgs (s : Machine.State) (k : String) := (s.log.flatMap (·.messages)).filter (·.kind == k)
def beginNight (p : Machine.Program) (seed : Machine.State) (x d : Nat) : IO Machine.State := do
  let entered ← step p (board seed x d)
  check entered "phase" (txt "9")
  check entered "meter" (.just (.n x))
  check entered "dead" (seq Casting.cardT [])
  let menu ← toPoint p entered "九任意"
  check menu "dead" (seq Casting.cardT [.key "卡" "护士"])
  check menu "raises" (.b true)
  check menu "demands" (textList [])
  insist (hits menu "日末提交" == 0 && (msgs menu "主人公死亡").isEmpty) "任意项前已主死"
  insist ((msgs menu "揭示").map (·.args) == [["护士","深潜者"]]) "死时揭示"
  return menu

def reward (p : Machine.Program) (q : Machine.State) (attempt loss : Bool) : IO Machine.State := do
  let s ← toPoint p (← step p q close) "奖励"
  check s "phase" (txt "轮末")
  insist (hits s "日末提交" == (if attempt then 1 else 0)) "发狂请求次数"
  insist ((msgs s "主人公死亡").length == (if loss then 1 else 0)) "主死次数"
  return s

def route (p : Machine.Program) (s : Machine.State) := do
  step p (← toPoint p (← step p s decline) "分流")

def skipped (s : Machine.State) (d : Nat) : IO Unit := do
  check s "loop" (.n 1)
  if d == 1 then
    insist (s.pc == pc "决战准备") "尚余轮时应进决战"
  else
    insist (Machine.outcome s == some ["J"]) "无决战 J 胜"

def regression (seed : Machine.State) (d : Nat) : IO Unit := do
  let p := Round.program
  let menu ← beginNight p seed 3 d
  check menu "meter" (.just (.n 4))
  let result ← reward p menu true true
  check result "demands" (textList ["主人公死亡"])
  skipped (← route p result) d
  let low := put menu [("meter",.just (.n 3))]
  let safe ← reward p low false false
  check safe "meter" (.just (.n 3))
  insist (Machine.outcome (← route p safe) == some heroes) "降至 3 胜利"
  let guarded := put menu [("soldier",.b true)]
  let alive ← reward p guarded true false
  insist (Machine.outcome (← route p alive) == some heroes) "军人保护且无独立失败"
  let failed ← reward p (put guarded [("y",.key "规则" "WM.R5")]) true false
  check failed "demands" (textList ["失败","最终日完"])
  insist ((msgs failed "轮末失败依据").map (·.args) == [["WM.R5"]]) "军人不挡轮末条件"
  skipped (← route p failed) d
  -- 提前死亡在阶段 7 尾输入，不借用已发生的阶段 9 历史。
  let early := {put (board seed 4 d) [("phase",txt "7"),
    ("demands",textList ["主人公死亡"])] with pc := pc "事件步尾"}
  let bypass ← toPoint p early "奖励"
  insist (hits bypass "九强制" == 0 && hits bypass "日末提交" == 0 &&
          (msgs bypass "主人公死亡").isEmpty) "提前死亡不再补日末"
  skipped (← route p bypass) d
  IO.println s!"WM d={d} 深潜者 3→4、任意后单次、回落、军人保护、独立失败、阶段 7 已死通过"

open Rule.Casting
def earlier : Formula :=
  let a := v Dusk.closeTest.arg
  let x := get (get (nth (.field .past "meter")) (.lit (.null .nat))) (.n 0)
  {Dusk.closeTest with body := .bin .and a.first (.bin .and a.second.first (le (.n 4) x))}
def noSkip : Formula :=
  let a := v Dusk.route.arg
  let more := lt (.n 0) a.second.second.second.first
  let duel := a.second.second.second.second
  let body := E.cond a.first
    (.cond more (Casting.txt "下一轮") (.cond duel (Casting.txt "决战准备") (Casting.txt "J胜")))
    (Casting.txt "胜利")
  {Dusk.route with body}
def capped : Formula :=
  let x := Dusk.rise.body
  {Dusk.rise with body := .cond (le (.n 30) x) (.n 30) x}

def variant (term : Formula) (atPoint : Nat) : IO Machine.Program := do
  let p := Round.program
  let some (old,tail) := locate term.key p.library | throw (IO.userError ("缺式 " ++ term.key))
  insist (old != term && p.library.countP (·.key == term.key) == 1) ("未形成单式副本 " ++ term.key)
  IO.ofExcept (checkOne p.schema atPoint tail term)
  return {p with library := p.library.map fun e => if e.key == term.key then term else e}

def mutants (seed : Machine.State) : IO Unit := do
  let p := Round.program
  let menu ← beginNight p seed 3 1
  let early ← variant earlier 54
  let drift ← beginNight early seed 3 1
  insist (drift == menu) "入口错读在任意项结束前出现额外差异"
  let good ← step p menu close
  let bad ← step early drift close
  insist (good.pc == pc "日末提交" && bad.pc == pc "换日") "漏检阶段入口误判"
  IO.println "检出入口值副本，3→4 后日末提交变为换日"
  let lost ← variant noSkip 83
  let before ← reward p menu true true
  let branch ← toPoint p (← step p before decline) "分流"
  let good ← step p branch
  let bad ← step lost branch
  skipped good 1
  check bad "loop" (.n 2)
  insist (bad.pc == pc "商议") "漏检轮末阈值缺失"
  IO.println "检出轮末漏检副本，第一轮决战变为第二轮商议"
  let clamp ← variant capped 510
  let good ← beginNight p seed 30 1
  let bad ← beginNight clamp seed 30 1
  check good "meter" (.just (.n 31))
  check bad "meter" (.just (.n 30))
  IO.println "检出截断副本，30→31 变为 30→30"

def test : IO Unit := do
  let .ok (.arr rows) := Lean.Json.parse (← IO.FS.readFile "tests/configs.json")
    | throw (IO.userError "制作样例")
  let seed ← IO.ofExcept (Flow.beginGame Round.program Round.extra rows[0]!)
  for d in [0,1] do regression seed d
  mutants seed

end ReviewWM
def main := ReviewWM.test
