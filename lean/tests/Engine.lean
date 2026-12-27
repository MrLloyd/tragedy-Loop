import Model.Engine
import Adapter
open Lean Forward

def expect (v : Bool) (msg : String) : IO Unit :=
  unless v do throw (IO.userError msg)

def run (s : State) (ls : List Label) : IO State := do
  match replay s ls with
  | .ok t => return t
  | .error e => throw (IO.userError s!"重放 {e}")

def main : IO Unit := do
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "测试输入")
  for j in rows do
    let .ok c := Wire.decode j | throw (IO.userError "制作表")
    let .ok s := initializeGame c | throw (IO.userError "开局")
    for seat in allSeats do
      let some (v,ms) := observe s seat 0 | throw (IO.userError "初见")
      expect (v.secret == (if seat == "J" then some c else none) && v.d == c.d && ms.isEmpty) "初见隔离"
    expect (initializeGame {c with seats := 5}).toOption.isNone "非法表"
    let .ok ts := successors s 0 3 | throw (IO.userError "首队长")
    expect (ts.length == 3) "缺分支"
    for i in [:3] do
      let l := Label.pick heroes (.leader ⟨i % 3,Nat.mod_lt _ (by decide)⟩)
      let t ← run s [l]
      expect (ts[i]? == some t && s.log.isEmpty && t.now.leader.map Fin.val == some i) "分支隔离"
    expect (step s (.pick ["J"] (.leader 0))).toOption.isNone "非法代选"
    let start := [Label.pick heroes (.leader 0),.auto]
    let t ← run s start
    if c.m == "LL" then
      let .ok edges := successors t 0 100 | throw (IO.userError "抽取")
      expect (edges.length == 6) "六分配"
      for o in orders do
        let u ← run t [.draw o]
        for i in allSeats do
          expect (observe u i 2 == observe t i 2) "旧观察"
          let extra := project i (u.log.getLast?.map Entry.messages |>.getD [])
          expect (extra == if i == "J" then [] else [("字母",[(o.letters[i.toNat?.getD 0]?).getD ""])]) "字母可见性"
    if c.m == "FS" then
      let u ← run t [.pick heroes (.vote true),.auto]
      expect ((enabled u).toOption.map List.length == some 36) "答题域"
      let answer := Label.pick heroes (.answer ("医生","单") "平民")
      let v ← run u [answer]
      expect ((outcome v.now).isNone) "提前终局"
      let w ← run v [.auto]
      expect (outcome w.now == some ["J"] && (enabled w).toOption == some []) "错误首答"
      let .error (index,_) := replay s (start ++ [.auto]) | throw (IO.userError "接受非法后缀")
      expect (index == 2) "首差步号"
      let empty := appendEdge t .auto (t.now,[])
      expect (empty.log.length == 3 && observe empty "J" 3 == observe t "J" 2) "空消息"
      let one := Instruction.pick ["J"] (.area "医院") [] (fun _ => (t.now,[]))
      expect (one.labels == [.pick ["J"] (.area "医院")]) "单项选择"
    IO.println s!"{c.m} 初态与分支通过"
