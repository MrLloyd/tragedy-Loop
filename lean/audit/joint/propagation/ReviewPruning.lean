import Protagonist.Protocol

/-! 第四层清单的独立反例。实局段只用授权目标，抽象反例只喂已经接入入口的
    关系、库存和原位操作，不把给定关系称为已从实局构造。 -/
namespace Audit.ReviewPruning
open Lean Rule Machine Joint Joint.Support Joint.Support.Network

def demand (ok : Bool) (tag : String) : IO Unit :=
  unless ok do throw (IO.userError tag)

def query (cfg : Json) (s : State) (a : String) : IO Query := do
  let j ← IO.ofExcept (Protocol.groupedView Round.program s cfg a (a == "joint") s.log.length)
  let .accepted q ← IO.ofExcept (intake ((j.setObjVal! "audience" (.str a)).setObjVal!
    "authorized" (toJson (a == "joint")))) | throw (IO.userError "原始投影未受理")
  demand (exactView q.target s) "受理后与原历史不等"
  return q

def play (c : Json) (ls : List Json) : IO State := do
  let r ← IO.ofExcept (Flow.beginGame Round.program Round.extra c)
  IO.ofExcept (ls.foldlM (Protocol.takeStep Round.program) r)

def mz (left right : Json) : IO Unit := do
  let get := fun j k => Key.fld j k
  let c := get left "config"
  let d := get right "config"
  let x := Key.items (get left "labels")
  let y := Key.items (get right "labels")
  let p ← play c (x.take 133)
  let r ← play d (y.take 133)
  let s ← play c x
  let t ← play d y
  for a in ["0","1","2","joint"] do
    let qa ← query c s a
    let qb ← query d t a
    let hidden := a == "0" || a == "1"
    demand (exactView qa.target r == hidden && exactView qb.target p == hidden) "前缀越权"
    demand (fits qa.target t == hidden && fits qb.target s == hidden) "组界被折叠"
    let some n ← IO.ofExcept (normalize Round.program p) | throw (IO.userError "缺单槽")
    let some m ← IO.ofExcept (normalize Round.program r) | throw (IO.userError "缺双槽")
    let one := Frontier.remaining false qa.target p n []
    let two := Frontier.remaining false qb.target r m []
    let mix := Frontier.remaining false qa.target r m []
    let rev := Frontier.remaining false qb.target p n []
    demand (one.length == (if hidden then 11 else 1) &&
      two.length == (if hidden then 121 else 1) &&
      mix.length == (if hidden then 121 else 0) && rev.length == (if hidden then 11 else 0))
      s!"破局 {a} 本位和交叉原行 {one.length},{two.length},{mix.length},{rev.length}"
    IO.println s!"MZ 133→134 {a}  单 {one.length} 双 {two.length} 单问双 {mix.length} 双问单 {rev.length}"

def ll (item : Json) : IO Unit := do
  let c := Key.fld item "config"
  let labels := Key.items (Key.fld item "labels")
  let p ← play c (labels.take 2)
  let some n ← IO.ofExcept (normalize Round.program p) | throw (IO.userError "缺抽签")
  let mut domains : List (List Label) := []
  for (a,order) in [("0","ABC"),("1","BAC"),("2","ABC")] do
    let draw := Json.mkObj [("draw",Json.mkObj [("order",.str order)])]
    let s ← play c (labels.set 2 draw)
    let q ← query c s a
    let vals := Frontier.remaining false q.target p n []
    demand (vals.length == 2) s!"{a} 单席未保两解"
    domains := vals :: domains
  demand ((n.page 0 n.dom.card).length == 6 && (n.page 0 n.dom.card).all
    (fun l => !(domains.all (fun vs => vs.contains l)))) "拼接了不存在的字母史"
  let some spec := (Key.items (Key.fld item "checks")).find? (fun s => Key.fld s "present" == .bool false)
    | throw (IO.userError "缺 AAC")
  let bad := Key.fld spec "query"
  let .conflict q _ ← IO.ofExcept (intake bad) | throw (IO.userError "AAC 未报矛盾")
  demand (Frontier.remaining false q.target p n []).isEmpty "联合重复字母误留"
  IO.println "LL 原 6 行，席 0、1、2 各 2 行，共同 0 行，AAC 入站及原行均否定"

def relations : IO Unit := do
  let value : Axis := ("值",["⊥","★","1","2"])
  let base := seed [value]
  let rows := fun vs => Factor.unary "可选" value (fun v => List.contains vs v)
  let yes := fun fs s => (support 0 base fs [("值",s)]).isSome
  let active := [rows ["⊥","1"]]
  let unknown := [rows ["⊥","★","1"]]
  demand (yes active "⊥" && yes active "1" && !yes active "2" && yes unknown "★") "必要域误强制"
  demand (yes [rows ["1","2"]] "1" && yes [rows ["1","2"]] "2" &&
    (support 0 base [rows ["1"],rows ["2"]] []).isNone) "交替两种解释与共同要求混淆"
  let a : Axis := ("字",["A","B","C"])
  let b : Axis := ("数",["1","2","3"])
  let ab := seed [a,b]
  let edge := fun (extra : String) => Factor.binary "关系" a b (by decide) fun u v =>
    (u == "A" && v == "1") || (u == "B" && v == "2") || (u == "C" && (v == "3" || v == extra))
  let cut := Factor.unary "撤三" b (· != "3")
  let force := Factor.unary "强制丙" a (· == "C")
  let d := (run (build 0 ab [edge "",cut])).domain
  demand (d == [("字","A"),("字","B"),("数","1"),("数","2")] &&
    (support 0 ab [edge "",cut,force] []).isNone && (support 0 ab [force,cut,edge ""] []).isNone)
    "丙应在撤三时失去最后支持"
  for k in ["1","2"] do
    demand (support 0 ab [edge k,cut,force] [("数",k)]).isSome "漏行导致误删"
  let x : Axis := ("x",["0"])
  let y : Axis := ("y",["0"])
  let xy := seed [x,y]
  let z := Factor.binary "零零" x y (by decide) (· == ·)
  demand ((run (build 0 xy [z])).domain == xy.domain && (support 0 xy [z] xy.domain).isSome)
    "删后域循环自证"
  IO.println "必要域停用、未知、互斥，丙失去末行、另两行各恢复，零零双端保留"

def capacity : IO Unit := do
  let stock : List Nat := [1,2,3]
  let all := List.replicate 3 [1,2]
  demand (Matching.rejects all stock && Matching.strictCut all stock [1,2]) "无关空槽被计入"
  demand (!Matching.rejects (List.replicate 3 stock) stock &&
    !Matching.rejects (all.take 2) [1,2]) "额外槽和免占均须重查"
  demand (Matching.rejects [[1],[1],[2,3]] stock &&
    Matching.rejects [[1],[1]] [1,2] && !Matching.rejects [[1],[1]] [1,1])
    "残余缺口或相同身份副本重数"
  demand (Matching.supported [1,2] [[1]] [1,2] true == [2] &&
    Matching.supported [1,2] [[1,2]] [1,2] true == [1,2]) "头值没有固定后核对"
  let uses : Axis := ("必耗",["1","2"])
  let quota : Axis := ("可供",["1","2"])
  let allow := Factor.binary "限次" uses quota (by decide) fun a b => a == "1" || b == "2"
  let test := fun u q => (support 0 (seed [uses,quota]) [allow] [("必耗",u),("可供",q)]).isSome
  demand (!test "2" "1" && test "1" "1" && test "2" "2" && test "1" "2") "限次反证期限"
  IO.println "子集容量、无关槽、免占、额外槽、残余缺口、同面副本、固定占用及四种收支通过"

def scope : IO Unit := do
  let src : Axis := ("来源",["直接","静默前置","两次各一","未查"])
  let out : Axis := ("结果",["0","1","2","3"])
  let cause := Factor.binary "结果" src out (by decide) fun a b =>
    if a == "直接" then b == "0" else if a == "未查" then true else b == "2"
  let ask := fun (k : String) (allowed : List String) => (support 0 (seed [src,out])
    [cause,Factor.unary "分支" src (allowed.contains ·)] [("结果",k)]).isSome
  demand (!ask "2" ["直接"] && ask "2" ["静默前置"] && ask "2" ["两次各一"] &&
    ask "3" src.2 && !ask "3" (src.2.take 3)) "来源丢失或把未查当作已证范围"
  let parent : Axis := ("父",["a","b","c","d"])
  let keep := fun (child : List String) => (support 0 (seed [parent])
    [Factor.unary "子" parent (child.contains ·)] [("父","d")]).isSome
  demand (!keep ["a","b"] && !keep ["b","c"] && !keep ["c"] && keep ["c","d"] &&
    !keep ["e"]) "覆盖、兄弟与父外"
  let ab := Factor.unary "A 且 B" parent (· == "b")
  let same := seed [parent]
  demand ((support 0 same [ab] [("父","d")]).isNone &&
    (support 0 same [] [("父","d")]).isSome) "向少前提兄弟误推广"
  IO.println "直接、静默前置、组合、未知与已证界，漏支、父外和兄弟少条件通过"

end Audit.ReviewPruning

open Audit.ReviewPruning
def main : IO Unit := do
  relations
  capacity
  scope
  let rows := (← IO.FS.readFile "audit/joint/propagation/BoundedInputs.jsonl").splitOn "\n"
  let data ← IO.ofExcept ((rows.filter (· != "")).mapM Lean.Json.parse)
  let named := fun tag => data.find? (fun r => Joint.Key.fld r "name" == .str tag)
  let some x := named "07-MZ-1" | throw (IO.userError "MZ 1")
  let some y := named "07-MZ-2" | throw (IO.userError "MZ 2")
  let some z := named "06-LL-ABC" | throw (IO.userError "LL")
  mz x y
  ll z
