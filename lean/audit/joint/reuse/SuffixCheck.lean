import Protagonist.StepReuse

namespace Audit.SuffixCheck
open Rule Machine Joint Joint.StepReuse

#synth DecidableEq (String × V)
#synth DecidableEq V
#synth DecidableEq Ty
#synth LawfulBEq Joint.StepReuse.Key
example : (inferInstance : DecidableEq V) = V.dec := rfl
#check V.dec
#print axioms V.dec
#check V.decs
#print axioms V.decs
#check Rule.instDecidableEqTy
#print axioms Rule.instDecidableEqTy
#check Suffix.select
#print axioms Suffix.select
#check Suffix.mismatch
#print axioms Suffix.mismatch
#check Suffix.longest
#print axioms Suffix.longest
#check Suffix.value
#print axioms Suffix.value
#check Suffix.shape
#print axioms Suffix.shape
#check Suffix.rebuild_eq
#print axioms Suffix.rebuild_eq
#check adapt_eq
#print axioms adapt_eq
#check Cell.valid
#print axioms Cell.valid
#check missCell_eq
#print axioms missCell_eq
#check Joint.StepReuse.request_eq
#print axioms Joint.StepReuse.request_eq
#check afterScope
#print axioms afterScope
#check committedScope
#print axioms committedScope
#check resumedScope
#print axioms resumedScope
#check onceScope
#print axioms onceScope

private def verify (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def rows (x y : Row) (flags : Option (Bool × Bool)) : IO Unit := do
  let r := Suffix.select x y
  verify (r.map (fun c => (c.whole,c.used)) == flags) "行标志"
  if let some c := r then verify (c.row == y) "行值"

def checkRows : IO Unit := do
  let a : String × V := ("x",.n 0)
  let b : String × V := ("x",.n 1)
  let c : String × V := ("x",.n 2)
  rows [] [] (some (true,false))
  rows [] [a] none
  rows [a] [] none
  rows [a] [b,a] none
  rows [a,b] [a] none
  rows [a,b,c] [a,b,c] (some (true,true))
  rows [a,b,c] [a,a,c] (some (false,true))
  rows [a,b] [a,c] (some (false,false))
  rows [a] [("y",.n 0)] (some (false,false))
  let deep := fun (t : Ty) => V.just (.pair (.b false) (.null (.opt (.pair .nat t))))
  let diffs : List (V × V) := [
    (deep .nat,deep .bit), (.key "甲" "同",.key "乙" "同"),
    (.many .set .nat [],.many .bag .nat []),
    (.many .seq .nat [],.many .seq .bit []),
    (.many .set .nat [.n 1,.n 2],.many .set .nat [.n 2,.n 1]),
    (.many .bag .bit [.b true],.many .bag .bit [.b true,.b true])]
  for (u,v) in diffs do
    rows [("x",u)] [("x",v)] (some (false,false))
    rows [("x",u),a,b] [("x",v),a,b] (some (false,true))
  let l : Label := ⟨.auto,[]⟩
  let early : Event := ⟨l,[⟨["1"],"旧",["参数"]⟩],[c],.finish "1" []⟩
  let s : State := ⟨[a,b],.finish "0" [],[early]⟩
  let t := record s l [⟨["0"],"新",[]⟩] [c,b] s.pc
  verify (Suffix.rebuild s t == t) "同标签旧事件被覆盖"
  let n : Normal := ⟨.auto,[],.rows [[]],.none,
    {key := "", point := 0, effect := {exits := []}},[],[]⟩
  let bad := Joint.StepReuse.Key.exec "" s n ⟨.auto,[.n 1]⟩
  let .error msg := (show Result State from adapt bad (original bad))
    | throw (IO.userError "错误被改为成功")
  verify (msg == "输入形状") "错误文本变化"
  IO.println "行后缀、旧日志和错误检查通过"

#eval checkRows
end Audit.SuffixCheck
