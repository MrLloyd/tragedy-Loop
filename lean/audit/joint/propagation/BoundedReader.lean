import Protagonist.Protocol
import audit.joint.propagation.ActionMatrix

/-! 从旧记录无反馈的八项中，按实际声明及首读造有差、无差的两个条件。
直接求值对照只替换一个冻结字段，不能当作从制作合法达到的历史。 -/
namespace Audit.BoundedReader
open Lean Rule Machine Joint Audit.ActionMatrix

def ids := ["0","1","2"]

def getField (s : State) (k : String) : IO V := do
  let some v := s.now.lookup k | throw (IO.userError k)
  return v

def emit (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def expectPair (before after : State) (key : String) (reader : E) (x y : V) : IO Unit := do
  let prior ← getField before key
  check ((← getField after key) != prior && x != y) s!"{key} 未写或无差"
  let read := fun s => eval Round.program.library (Rule.Source.view (snapshot s)) [] reader
  let a ← IO.ofExcept (read (replace after [(key,prior)]))
  let b ← IO.ofExcept (read after)
  check (a == x && b == y) s!"{key} 撤写/原值 {repr a} {repr b}"
  emit s!"{key} 撤写→实写 {repr a}→{repr b}"

def atZone (a : String) := V.pair (card a) (V.key "区域" "医院")

def extra (s : State) (key : String) (v : V) : IO State := do
  let .many k t vs ← getField s key | throw (IO.userError key)
  return replace s [(key,.many k t (vs ++ [v]))]

def walk (s : State) (seqNo : List Nat) : IO State := do
  let mut t := s
  for p in seqNo do
    let n ← normal t
    let [l] := n.labels | throw (IO.userError s!"点 {p} 非单值")
    check (p == n.node.point) s!"预期 {p}，实得 {n.node.point}"
    t ← IO.ofExcept (step Round.program t l)
  return t

def declare (root : State) (a : String) (i : Nat) : IO State := do
  let l := label a i
  let n ← normal root
  check (n.node.point == 200 && n.accepts l) s!"{a}/{i} 声明"
  let t ← IO.ofExcept (step Round.program root l)
  check ((Frontier.remaining false (view t ids) root n []).contains l)
    s!"{a}/{i} 旧目标"
  return t

def silent (root : State) (a : String) (i : Nat) : IO State := do
  let t ← declare root a i
  let u ← walk t [201,202,203,204,218,48]
  check ((← normal u).node.point == 200 && view t ids == view u ids)
    s!"{a}/{i} 声明后不应新增反馈"
  return u

def feedback (s : State) (l : Label) (t u : State) : IO Unit := do
  let n ← normal s
  let old := view t ids
  let fresh := view u ids
  let bad : Msg := ("盘面",["阶段","=","9",";"])
  let wrong := (old.zip fresh).map fun (x,y) =>
    if x.msgs == y.msgs then y else
      {y with msgs := x.msgs ++ [bad] ++ y.msgs.drop x.msgs.length}
  check (old != fresh && readable bad && fits wrong t && !fits wrong u &&
         (Action.rows wrong s n []).contains l.values && EffectSupport.keep wrong s n l.values &&
         !Interval.keep wrong s n l.values && (Frontier.remaining false fresh s n []).contains l &&
         !(Frontier.remaining false wrong s n []).contains l &&
         !(Frontier.remaining true wrong s n []).contains l)
    s!"点 {n.node.point} 未在本次声明区分实录和相同前缀的错误后续"
  let delta := (old.zip fresh).map fun (x,y) => y.msgs.drop x.msgs.length
  emit s!"点 {n.node.point} 旧留、实留、错删，新收 {repr delta}"

def probe (base : State) : IO Unit := do
  let area := fun z => V.key "区域" z
  let h ← extra (board base "手下" 1 3) "tokens" (token "手下" "不安" 6)
  let h' ← silent h "手下" 1
  expectPair h h' "eventBan" (.call "G8.通过" (.lit (atZone "手下"))) (.b true) (.b false)

  let b := board base "从者" 1 4
  let b' ← silent b "从者" 1
  let a := card "男学生"
  let targets := seq Deal.locT [a.pair (area "神社")]
  expectPair b b' "protection" (.call "G2.跟随" (.lit targets))
    (seq (.opt Casting.cardT) [.null Casting.cardT]) (seq (.opt Casting.cardT) [.just a])
  let kill := E.call "G3.冻结请求" (Death.death (.n 0) (.lit a))
  expectPair b b' "protection" kill.first
    (.many .set Casting.cardT [a]) (.many .set Casting.cardT [card "从者"])

  let r := board base "军人" 2 5
  let r' ← silent r "军人" 2
  let hit := E.call "G3.冻结请求" (Death.loss (.n 0))
  expectPair r r' "soldier" hit.second.second (.b true) (.b false)

  let atShrine := fun a => E.call "G2.直接" (.lit (seq Deal.locT [(card a).pair (area "神社")]))
  let toShrine := fun a => (card a).pair (area "神社")
  let d ← extra (board base "医生" 2 3) "loc" (atZone "住院患者")
  let d' ← silent d "医生" 2
  let on := [atZone "医生",atZone "男学生"]
  expectPair d d' "free" (atShrine "住院患者")
    (seq Deal.locT (on ++ [atZone "住院患者"])) (seq Deal.locT (on ++ [toShrine "住院患者"]))

  let girl := "小女孩"
  let g := board base girl 1 3
  let g' ← silent g girl 1
  let initial ← getField g "loc"
  let finish := seq Deal.locT [toShrine girl,(card "男学生").pair (area "学校")]
  expectPair g g' "free" (atShrine girl) initial finish
  let g0 ← silent g girl 2
  check ((← getField g0 "loc") == initial) "小女孩未解禁时应原地"
  let t ← declare g' girl 2
  let u ← walk t [201,202,203]
  check ((← getField u "loc") == finish) "小女孩解禁后应实移"
  feedback g' (label girl 2) t u

  let z := board base "巫女" 1 3
  let _ ← silent z "巫女" 1
  let z' ← extra z "tokens" (token "神社" "密" 1)
  let t ← declare z' "巫女" 1
  let u ← walk t [201,202,203]
  check ((← getField u "tokens") == (← getField z "tokens")) "巫女撤去神社一密"
  feedback z' (label "巫女" 1) t u

  let s := board base "妹妹" 1 5
  let t ← declare s "妹妹" 1
  let w ← walk t [201,202,203,204,227]
  let n ← normal w
  check (n.node.point == 205 && view w ids == view t ids && n.labels.length > 1)
    "妹妹内调前缀"
  let batch ← n.labels.mapM (fun l => IO.ofExcept (step Round.program w l))
  for p in batch do
    feedback s (label "妹妹" 1) t p
    for k in [["0"],["1"],["2"],ids] do
      let q := view p k
      let rows := Frontier.remaining false q w n []
      for (l,o) in n.labels.zip batch do
        check (rows.contains l == fits q o && EffectSupport.keep q w n l.values == fits q o)
          "205 单席或联合列跨参"
  emit s!"妹妹 205 域 {n.labels.length}，四权限全交叉"

end Audit.BoundedReader

def main : IO Unit := do
  let .ok (.arr cs) := Lean.Json.parse (← IO.FS.readFile "tests/configs.json")
    | throw (IO.userError "缺初态")
  let base ← IO.ofExcept (Rule.Flow.beginGame Rule.Round.program Rule.Round.extra cs[0]!)
  Audit.BoundedReader.probe base
