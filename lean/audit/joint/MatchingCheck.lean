import Protagonist.Matching
/-! 独立小图验算。全量排列和所有单边撤销只用于本测试。 -/
open Joint Joint.Matching
namespace Audit.Matching

def check (ok : Bool) (description : String) : IO Unit := do
  unless ok do throw <| IO.userError description

def collect (f : Family α) := (List.range f.size).filterMap f.get

def brute (g : Graph Nat) (stock : List Nat) :=
  (Rule.Space.injections stock.length stock).eraseDups.filter fun xs =>
    xs.length == g.length && (g.zip xs).all fun (row,x) => row.contains x

def fullWitness (g : Graph Nat) (stock : List Nat) (m : Occupied) : Bool :=
  (m.map Prod.fst).mergeSort == List.range stock.length &&
  (m.map Prod.snd).mergeSort == List.range g.length &&
  m.all (fun (s,i) => ((g[i]?.getD []).contains (stock[s]?.getD stock.length)))

def verify (g : Graph Nat) (stock : List Nat) (old : Occupied := []) : IO (Check Nat) := do
  let found := repair g stock old
  let expected := brute g stock
  let msg := s!"域={g} 库存={stock} 旧匹配={old} 返回={repr found} 真值={expected}"
  check (rejects g stock old == expected.isEmpty) msg
  match found with
  | .full m => check (!expected.isEmpty && fullWitness g stock m) msg
  | .cut values => check (expected.isEmpty && strictCut g stock values) msg
  return found

def checkBits : IO Unit := do
  let slots := List.range 70
  let bits := mask [0,4,4,63,64,69]
  check (mask [] == 0 && remaining [] bits [] == [] &&
    remaining slots bits [63,4] == [0,64,69] && !(bits.testBit 70))
    "位集空行、重复许可、访问过滤或高位错误"
  check (repair ([] : Graph Nat) [] == .full [] && rejects [[]] ([] : List Nat))
    "空库存的增广或割错误"
  let wide := slots.map fun n => [n]
  let .full m := repair wide slots | throw <| IO.userError "高位末槽丢失"
  check (fullWitness wide slots m) "高位原配不合法"
  let moved := (wide.set 64 [69]).set 69 [64,69]
  let .full warm := repair moved slots m | throw <| IO.userError "高位撤销后修复失败"
  let .full cold := repair moved slots | throw <| IO.userError "高位重算失败"
  check (fullWitness moved slots warm && fullWitness moved slots cold &&
    warm.lookup 64 == some 69 && warm.lookup 69 == some 64) "高位绕行错误"
  let conflict := wide.set 64 [69]
  let .cut cut := repair conflict slots m | throw <| IO.userError "高位争槽未拒绝"
  check (cut == [69] && strictCut conflict slots cut) "高位割错误"
  IO.println "空库存与 70 槽高位访问、64↔69 热修复及冷重算、失败割 [69] 通过"

def exercise : IO Unit := do
  checkBits
  let stock := [0,1,2]
  let mut feasible := 0
  let mut deleted := 0
  let mut repaired := 0
  for mask in [:512] do
    let g := (List.range 3).map fun i => stock.filter fun s => mask.testBit (3*i+s)
    let baseline := brute g stock
    for shrink in [true,false] do
      let got := collect (assignments g stock shrink)
      check (got.length == baseline.length && baseline.all got.contains)
        s!"枚举不符 {g} {got} ≠ {baseline}"
    if let .full m ← verify g stock then
      feasible := feasible+1
      for (s,i) in m do
        deleted := deleted+1
        let revised := g.set i ((g[i]?.getD []).erase s)
        let warm ← verify revised stock m
        let cold ← verify revised stock
        match warm,cold with
        | .full _,.full _ => repaired := repaired+1
        | .cut _,.cut _ => pure ()
        | _,_ => throw <| IO.userError s!"修复与重算不一致 {revised}"
    let row := g.head!
    check (supported row g.tail stock true == stock.filter (fun a => baseline.any (·.head? == some a)))
      s!"删边与固定首行后暴力可行性不符 {g}"
  IO.println s!"3×3 全部 512 图，可行 {feasible}，撤销匹配边 {deleted}，增广成功 {repaired}，失败割 {deleted-repaired}"
  let forced := [[1],[0,1]]
  let .full rerouted ← verify forced [0,1] [(0,0),(1,1)] | throw <| IO.userError "未找到绕行"
  check (rerouted.lookup 0 == some 1 && rerouted.lookup 1 == some 0) "应经另一占用边增广"
  let caps := [0,0,1]
  for mask in [:64] do
    let g := (List.range 3).map fun i => [0,1].filter fun s => mask.testBit (2*i+s)
    let baseline := brute g caps
    let got := collect (assignments g caps true)
    check (got.length == baseline.length && baseline.all got.contains) "重复容量错误"
    let _ ← verify g caps
  let four := [0,1,2,3]
  let all := List.replicate 4 four
  let clash := [[0,1],[0,1],[0,1],[2,3]]
  let .cut cut ← verify clash four | throw <| IO.userError "三人争两槽未拒绝"
  check (cut.mergeSort == [0,1] && (assignments clash four true).size == 0) "割集错误"
  let parent := assignments all four true
  let child := assignments ([0]::all.tail) four true
  check ((collect parent).length == 24 && (collect child).length == 6 &&
      collect parent == collect (assignments all four true)) "24→6 或回退错误"
  check (collect (assignments ([] : Graph Nat) []) == [[]] &&
    collect (assignments [[]] [0]) == []) "空域错误"
  IO.println s!"重复容量 64 图，强制绕行={rerouted}，父域 24，固定边后 6，三人争两槽割={cut}，物化完整分配 0"

end Audit.Matching
def main : IO Unit := Audit.Matching.exercise
