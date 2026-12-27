import Rules.Round
import Rules.Protocol

/-! 正式表达实际求值。每次独立代入同一冻结盘，输出每个合法选项的完整效应积。
    这里不实现选择、事件效果或提交。预期见 review_event_rows.py。 -/
open Rule
namespace ReviewEventRows
def c := V.key "卡"
def a := V.key "区域"
def ev := V.key "事件"
def cards (xs : List String) := V.many .seq Casting.cardT (xs.map c)
def people := [("AI","都市"),("职员","都市"),("医生","医院"),("男学生","学校"),
               ("护士","都市"),("女学生","都市"),("班长","都市")]
def item (s : String) := (V.key "身份" (if s == "AI" then "关键人物" else "平民")).pair (.null Casting.roleT)
def marks : List (String × String × Nat) :=
  [("都市","密",2),("医院","密",2),("学校","密",2),("神社","密",2),
   ("职员","密",1),("男学生","密",2),("AI","密",2),("AI","友",1),("AI","不安",1)]
def sample (seed : Machine.State) (m key : String) (ordinal : Nat) (called : Bool) :=
  let group := ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"].contains key
  let day : Row := [("m",.key "模组" m),("day",.n 1),("days",.n 2),
    ("y",.key "规则" (m++".R1")),("x",.many .seq Casting.ruleT []),
    ("meter",.just (.n 0)),("leader",.just (.key "席" "0")),("called",.b called),
    ("eventReal",.b (!called)),("firstHit",.b (!called)),("eventKey",ev key),
    ("eventActors",cards (if group then [] else ["AI"])),("actorZone",a (if group then "都市" else "候场")),
    ("eventTracks",.many .seq Event.planT [.many .seq Event.stageT [(ev key).pair (.n ordinal)]]),
    ("eventPrev",.many .seq (.opt Casting.cardT) [.just (c "职员")]),("eventMoved",cards ["职员"]),
    ("eventAgents",.many .seq (.opt Deal.seatT) [.just (.key "席" "2")]),
    ("dead",cards ["护士","女学生","班长"]),("loc",.many .seq Deal.locT
      (people.map fun (s,z) => (c s).pair (a z))),
    ("roster",.many .seq Casting.castT (people.map fun (s,z) => (c s).pair
      (.pair (.just (item s)) (.pair (.just (a z)) (.many .seq Casting.sourceT []))))),
    ("roleMap",.many .seq Casting.ordT (people.map fun (s,_) => (c s).pair (item s))),
    ("tokens",.many .seq Deal.countT (marks.map fun (s,k,n) =>
      .pair (.pair (.key "位置" s) (.key "种类" k)) (.n n)))]
  {seed with now := day.foldl (fun r (k,x) => overwrite r k x) seed.now}

def check : IO Unit := do
  let .ok (.arr rows) := Lean.Json.parse (← IO.FS.readFile "tests/configs.json")
    | throw (IO.userError "制作样例")
  let seed ← IO.ofExcept (Flow.beginGame Round.program Round.extra rows[0]!)
  for (key,_,count) in Event.catalogue do
    for i in [:count] do
      for called in [false,true] do
        let s := sample seed ((key.splitOn ".").headD "") key i called
        let snap := restrict Round.program.schema 310 (Machine.snapshot s)
        let actual ← IO.ofExcept (eval Round.program.library snap [] (.call "G8.分量" (.n 0)))
        IO.println (Lean.toJson (key,i,called,Protocol.render actual)).compress

end ReviewEventRows
def main := ReviewEventRows.check
