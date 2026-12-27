import Model
open Forward
def labelsPage (i : Instruction) : Bool :=
  let xs := i.labels
  (List.range (xs.length+2)).all fun n =>
    [0,1,2,5,29].all fun k => i.page n k == (xs.drop n).take k
def demo (n : Nat) : Instruction := .power ["2"] "推理" ["甲","乙","丙"] n (by simp) (fun _ => ({},[]))
#guard labelsPage (demo 0) && labelsPage (demo 3)
#guard labelsPage (.grid ["J"] [[("甲",1)],[("乙",2)]] [["学校"],["医院"],["神社"]] (by simp) fun _ => ({},[]))
#guard (demo 37).page 0 1 == [.pick ["2"] (.choice "推理" (List.replicate 37 "甲"))]
#guard (demo 37).page (3^37-1) 2 == [.pick ["2"] (.choice "推理" (List.replicate 37 "丙"))]
#guard ((demo 37).apply? (.pick ["2"] (.choice "推理" (List.replicate 37 "乙")))).isSome
#guard ((demo 37).apply? (.pick ["2"] (.choice "推理" (List.replicate 37 "丁")))).isNone
