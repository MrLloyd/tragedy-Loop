import Space.Binding
open Rule.Space

#print axioms Rule.Space.Domain.accepts_iff
#print axioms Rule.Space.Domain.card_eq
#print axioms Rule.Space.Domain.nth_eq
#print axioms Rule.Space.Domain.page_eq
#print axioms Rule.Space.Domain.page_join
#print axioms Rule.Space.Domain.placement
#print axioms Rule.Space.private_iff

def verify (p : Bool) (msg : String) : IO Unit :=
  unless p do throw (IO.userError msg)

def main : IO Unit := do
  let no : Domain Nat := .rows []
  let one : Domain Nat := .rows [[9]]
  verify (no.openAt .required == .emptyStep && no.openAt .optional == .absent &&
    no.openAt .elective == .request true no && one.openAt .required == .request false one)
    "空段、可选或唯一目标处理错误"
  verify (one.extend [7] [8] == none && one.extend [7] [9] == some [7,9]) "重选后沿用旧目标"
  let sum := (one.tag 3).sum (one.tag 4)
  verify (sum.enumerate == [[3,9],[4,9]] && !sum.accepts [9]) "互斥和选错分支"
  let cols : List (Coordinate Nat Nat) := [⟨[0],[],[1,2]⟩,⟨[1],[2],[3,4]⟩]
  let a := [([0],2),([1],4)]
  verify ((List.range 4).map (deliver cols [] a) == [some [2],some [4],some [4],some []])
    "额外可见席或互相隐藏"
  verify (deliver cols [] [([1],2),([0],4)] 0 == none && deliver cols [] [([0],2)] 0 == none &&
    deliver cols [.forbid [(0,2),(1,4)]] a 0 == none) "越权代填、缺坐标或禁止组合"
  let letters : Domain Nat := .inject 3 [0,1,2]
  verify (letters.enumerate == [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
    && !letters.accepts [0,0,1]) "六种双射"
  let positions : Domain Nat := .cross (.choose 2 [2,1,3,2]) (.inject 2 [6,7,8])
  verify (positions.card == 18 && positions.page 5 2 == [[2,1,8,7],[2,3,6,7]] &&
    !positions.accepts [1,2,7,6] && !positions.accepts [2,1,7,7]) "组合/排列切换"
  let all : Domain Nat := .power 6 [0,1,2]
  let constrained := all.screen [.eq 1 4,.eq 2 5]
  verify (all.card == 729 && constrained.card == 81 &&
    !constrained.accepts [0,0,0,0,0,1] && constrained.accepts [0,1,2,0,1,2])
    "六次指定与两处同目标"
  let ds : List (Domain Nat) := [no,one,sum,letters,positions,.grid [],.grid [[2],[]],
    .power 0 [],.power 1 [],.choose 4 [1,2],.inject 3 [3,3,2],.cross (.rows [[],[1]]) one,
    .screen (.grid [[0,1],[1,2]]) [.ne 0 1,.allow 0 [0]],constrained]
  for d in ds do
    let ref := d.enumerate
    verify (ref.length == d.card && ref.all d.accepts) "完整域"
    let mut rows := []
    for off in [:d.card+8:7] do
      let page := d.page off 7
      verify (page == (ref.drop off).take 7) "分页顺序"
      rows := rows ++ page
    verify (rows == ref) "分页拼接"
  let huge : Domain Nat := .power 192 [0,1]
  let k := 2^192
  let zero := List.replicate 192 0
  let last := List.replicate 192 1
  let start ← IO.monoNanosNow
  verify (huge.card == k && huge.page 0 1 == [zero] && huge.page (k-1) 3 == [last] &&
    huge.page k 1 == [] && (huge.screen [.eq 0 1]).page 0 1 == [zero])
    "超字长索引"
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"通过 {ds.length} 种域，729→81，四席私有坐标，2^192 首末及边界页与首项筛选 {elapsed} ns。"
