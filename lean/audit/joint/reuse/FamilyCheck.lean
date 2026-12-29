import Protagonist.Protocol
import Protagonist.Fairness

open Joint Lean

#check Make.noHermit_iff
#check assemble_zero
#check Plan.family_zero
#check Session.layer_eq
#check Session.page_eq
#check Session.page_forget
#check Session.advance_forget
#check Session.run_forget
#print axioms Make.noHermit_iff
#print axioms assemble_zero
#print axioms Plan.family_zero
#print axioms Session.layer_eq
#print axioms Session.page_eq
#print axioms Session.page_forget
#print axioms Session.batch_forget
#print axioms Session.advance_forget
#print axioms Session.run_forget
#print axioms Session.history_union_iff
#print axioms Session.key_union_iff

namespace Audit.FamilyCheck

def read (name : String) : IO Query := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"audit/joint/fixtures/{name}.json"))
  let .accepted q ← IO.ofExcept (intake (Json.mkObj [("audience",.str "joint"),
    ("authorized",.bool true), ("views",Key.fld j "views")])) | throw (IO.userError "未受理")
  return q

def verify (q next : Query) : Except String Unit := do
  let s ← Session.start q 1 []
  let some f := s.shared | throw "普通计划未复用"
  let some j := f.val.get 0 | throw "零层首项为空"
  let empty := {s with initial := Family.ofList []}
  let t ← empty.advance 4
  unless t.turn == 4 && t.saved.isEmpty && t.address == ⟨1,0⟩ do throw "替换或调度错误"
  let depth := 4 * (q.target.map (·.msgs.length)).foldl max 0 + 17
  unless q.budget t.address.cap == depth do throw "正层折深"
  let ref ← examine true q j.compress depth
  let u ← t.advance 1
  unless !ref.isEmpty && u.turn == 5 && u.saved.map Hit.path == ref.reverse.map Hit.path &&
      u.saved.map Hit.writing == ref.reverse.map Hit.writing do throw "正层丢失或错序"
  unless next.extendsOld q do throw "追加样本错误"
  let b ← Session.start next 2 (u.saved.take 1)
  let c ← ({b with initial := Family.ofList []}).advance 5
  unless c.turn == 4 && c.prior.isEmpty && c.shared.isSome do throw "追加优先项"
  let d ← c.advance 1
  unless d.turn == 5 do throw "追加正层"
  let panel : Msg := ("盘面",["阶段","=","轮初",";","角色","仙人","=","神社","活",";"])
  let test := {q with target := q.target.map fun v => {v with msgs := panel :: v.msgs}}
  let hermit ← Session.start test 3 []
  unless hermit.shared.isNone && (hermit.layer 1).size == (hermit.plan.family 1).size &&
      (Session.blocked q 4 "冲突").shared.isNone do throw "守卫失败"
  unless Make.noHermit {q.seed with board := [("仙人甲","仙人")]} do throw "名称误判"

end Audit.FamilyCheck

def main : IO Unit := do
  IO.ofExcept (Audit.FamilyCheck.verify (← Audit.FamilyCheck.read "spent")
    (← Audit.FamilyCheck.read "same"))
  IO.println "替换、正层预算、追加、仙人及冲突检查通过"
