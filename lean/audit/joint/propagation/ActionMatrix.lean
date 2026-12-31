import Protagonist.Action

/-! 局部验收。由正式初态替换六友好输入，以下逐项检查不声称替换盘可达。
    先按独立 K1–K3 阈值给出每个编号的一种参数，再取正规域与原步投影。
    真实制作与跨日、跨席核对在 ActionReplay 中。 -/
namespace Audit.ActionMatrix
open Lean Rule Rule.Machine Joint

def check (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw <| IO.userError why

def names : List (String × List (Nat × Bool)) :=
  [("局外人",[(3,false)]),("模仿犯",[(3,false)]),("神灵",[(3,true),(5,false)]),
   ("转校生",[(2,false)]),("临时工？",[(3,true)]),("手下",[(3,false)]),
   ("妹妹",[(5,false)]),("AI",[(3,true)]),("大人物",[(5,true)]),("从者",[(4,true)]),
   ("幻想",[(3,true),(4,false)]),("仙人",[(5,true)]),("UP主",[(3,false)]),
   ("小女孩",[(1,false),(3,true)]),("医生",[(2,false),(3,false)]),
   ("刑警",[(4,true),(5,true)]),("军人",[(2,true),(5,true)]),("异界人",[(4,true),(5,true)]),
   ("鉴别员",[(2,true),(5,true)]),("学者",[(3,false)]),("教主",[(3,false),(4,true)]),
   ("男学生",[(2,false)]),("女学生",[(2,false)]),("班长",[(2,false)]),("情报商",[(5,true)]),
   ("职员",[(3,false)]),("上位存在",[(3,true)]),("巫女",[(3,false),(5,true)]),
   ("大小姐",[(3,false)]),("偶像",[(3,false),(4,false)]),("护士",[(2,false)]),
   ("教师",[(3,false),(4,true)]),("媒体人",[(2,false),(2,false)])]

def expected := names.flatMap fun (a,items) => items.zipIdx.map fun ((n,b),i) => (a,i+1,n,b)

def atSite (a : String) := if a == "巫女" then "神社" else if a == "大小姐" then "都市"
  else if a == "小女孩" then "学校" else "医院"

def recipient (a : String) := if a == "男学生" then "女学生" else "男学生"

def fields (a : String) (i : Nat) : List String :=
  let other := recipient a
  match a,i with
  | "刑警",1 | "神灵",1 | "AI",1 => ["1"]
  | "局外人",_ | "模仿犯",_ | "手下",_ | "学者",_ | "职员",_ | "巫女",1 |
    "小女孩",1 | "幻想",2 | "军人",2 | "医生",2 => []
  | "鉴别员",2 | "异界人",2 => ["媒体人"]
  | "仙人",_ => ["医院"]
  | "妹妹",_ => ["医生","1"]
  | "鉴别员",1 => [other,"女学生","密"]
  | "小女孩",2 => ["神社"]
  | "幻想",1 => [other,"神社"]
  | "教师",1 | "医生",1 => [other,"1"]
  | "上位存在",_ => [other,"绝"]
  | "班长",_ => ["友好+2","1"]
  | "情报商",_ => ["FS.R4"]
  | _,_ => [other]

def label (a : String) (i : Nat) : Label :=
  let later := if a == "仙人" then "媒体人" else if a == "学者" then "-1" else ""
  let params := [a,toString i,atSite a,later] ++ fields a i
  ⟨.pick ["0"],[.pair (.key "文本" "友好") (.many .seq textT (params.map (V.key "文本")))]⟩

def token (a k : String) (n : Nat) := V.pair (.pair (.key "位置" a) (.key "种类" k)) (.n n)
def face := V.pair (.key "身份" "平民") (.null Casting.roleT)
def card := V.key "卡"
def seq := V.many .seq
def replace (s : State) (changes : Row) := {s with
  now := changes.foldl (fun r (p : String × V) => overwrite r p.1 p.2) s.now}

def board (base : State) (a : String) (i limit : Nat) : State :=
  let z := V.key "区域" (atSite a)
  let other := recipient a
  let body := a == "仙人" || (i == 2 && ["异界人","鉴别员"].contains a)
  let extra := if body then ["媒体人"] else if a == "鉴别员" then ["女学生"]
    else if a == "妹妹" then ["医生"] else []
  let xs := a :: other :: extra
  let roster := xs.map fun k => V.pair (card k)
    (.pair (.just face) (.pair (.just z) (seq Casting.sourceT [])))
  let used := (Action.card "0" "友好+2" 1).pair (.pair (.key "牌区" "已用") (.null Deal.placeT))
  let changes := [("phase",V.key "文本" "6"),("leader",.just (.key "席" "0")),
    ("loop",.n 2),("day",.n 1),("meter",.just (.n 1)),
    ("inLoop",seq .nat [.n 1]),("territory",.just z),("extra.limit",.just (.n 2)),
    ("roster",seq Casting.castT roster),("zones",seq Deal.entryT [used]),
    ("roleMap",seq Casting.ordT (xs.map fun k => (card k).pair face)),
    ("loc",seq Deal.locT (xs.map fun k => (card k).pair z)),
    ("dead",seq Casting.cardT (if body then [card "媒体人"] else [])),
    ("tokens",seq Deal.countT [token a "友" limit,token other "不安" 4,token other "密" 2])]
  replace {base with pc := .live (.run ⟨"六友好",[]⟩) []} changes

def view (t : State) (ids : List String) : Target :=
  ids.zipIdx.map fun (p,k) =>
    ⟨p,visible t p,groupColumn (Protocol.choiceGroups ids t.log) k⟩

def normal (s : State) : IO Normal := do
  let some n ← IO.ofExcept (normalize Round.program s) | throw <| IO.userError "无正规形"
  return n

def once (s : State) (a : String) (i : Nat) (who phase : String) :=
  let stamp := V.pair (.n 2) (.pair (.n 1) (.key "文本" phase))
  let mark := stamp.pair (.pair (.key "席" who) (.pair (card a) (.n i)))
  replace s [("friendUses",seq Friendly.recordT [mark])]

def test (base : State) (a : String) (i limit : Nat) (bound : Bool) : IO Unit := do
  let s := board base a i limit
  let l := label a i
  let n ← normal s
  check (n.accepts l) s!"{a}{i} 不在域"
  check (!(← normal (board base a i (limit-1))).accepts l) s!"{a}{i} 阈下"
  check (!(← normal (once s a i "0" "6")).accepts l) s!"{a}{i} 本阶段已用"
  check ((← normal (once s a i "J" "5")).accepts l == !bound) s!"{a}{i} 跨方轮限"
  let t ← IO.ofExcept (step Round.program s l)
  let h := view t ["0","1","2"]
  let owner := view t ["0"]
  let actual := Action.rows h s n []
  check (actual.contains l.values && !actual.contains [V.pair (.key "文本" "结束") (seq textT [])] &&
    (Action.fastRows owner s n []).contains l.values) s!"{a}{i} 声明"
  let other := view t ["1"]
  check (Action.keep other s n l.values && Action.keep (view t ["2"]) s n l.values &&
    !(Action.keep (owner.map fun v => {v with msgs := v.msgs.filter (·.1 != "参数")}) s n l.values))
    s!"{a}{i} 本人参数"
  IO.println s!"K.{a}/{i} 200 友{limit} 轮限={bound} 实参={repr (fields a i)} 域 {n.dom.card}→{actual.length}"
  (← IO.getStdout).flush

def run (args : List String) : IO Unit := do
  let .ok (.arr cs) := Json.parse (← IO.FS.readFile "tests/configs.json")
    | throw <| IO.userError "制作样例"
  let base ← IO.ofExcept (Flow.beginGame Round.program Round.extra cs[0]!)
  let listed := expected.map fun (a,i,_,_) => (a,i)
  let live := Friendly.parameterGroups.flatMap Prod.fst
  check (listed.length == 46 && listed.eraseDups.length == 46 && live.length == 46 &&
    listed.all live.contains) "能力号双向清单"
  let mut misses := []
  for (a,i,n,single) in expected do
    if args.isEmpty || args.contains a then
      try test base a i n single
      catch e =>
        IO.println s!"{a}{i} 问题 {e}"
        misses := (a,i)::misses
  check misses.isEmpty s!"未通过 {repr misses}"

end Audit.ActionMatrix

def main (args : List String) : IO Unit := Audit.ActionMatrix.run args
