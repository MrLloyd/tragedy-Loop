import Quota
namespace Quota
open Joint Joint.Support Lean

def checkCases : IO Unit := do
  unless toJson (gainsOf twin) == toJson repeated &&
      misses "医生" (gainsOf twin) == ["1","1"] &&
      (inference twin).domain.contains (master,"医生") &&
      restrictSlots twin "FS.R3" ["FS.R6"] "医生" master none do
    throw (IO.userError "合成查询的局部支持")
  let g : Gain := ⟨"1","学校",[]⟩
  let here := {g with here := ["护士"]}
  for (gs,want) in [([g,g],[]),([g,here],["护士"]),([g,{g with cycle := "2"}],["医生","护士"])] do
    let p := ["医生","护士"]
    let (b,rs) := network p gs
    let d := (propagate rs b).domain
    unless (p.filter fun a => d.contains (master,a)) == want do
      throw (IO.userError "相邻反例")
  let v := twin.target.head!
  let stop := {twin with target := [{v with msgs := v.msgs ++ [("友好声明",[])]}]}
  unless (gainsOf stop).isEmpty do throw (IO.userError "声明未关闭")
  IO.println "重复位置、空区、换轮、友好声明通过"

#eval checkCases
end Quota
