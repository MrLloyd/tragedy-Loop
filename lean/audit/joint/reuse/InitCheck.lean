import Protagonist.Protocol

open Joint Lean

#print axioms Joint.Init.compute_eq
#print axioms Joint.Init.fetch_eq
#print axioms Joint.Init.retained
#print axioms Session.visit_eq
#print axioms Session.workItem_eq
#print axioms Session.one_eq
#print axioms Session.one_strip
#print axioms Session.advance_strip
#print axioms Session.run_strip
#print axioms failed_keeps

namespace Audit.InitCheck

theorem hit_unchanged {q : Query} (es : List (Joint.Init.Entry q)) (w : String)
    (hit : (Joint.Init.lookup w es).isSome) : (Joint.Init.fetch w es).2 = es := by
  unfold Joint.Init.fetch
  cases e : Joint.Init.lookup w es <;> simp [e] at *

theorem one_keeps {s t : Session} (done : s.one = .ok t) (w : String)
    (old : (Joint.Init.lookup w s.table.entries).isSome) :
    (Joint.Init.lookup w t.table.entries).isSome := by
  rw [Session.one_eq] at done
  cases e : s.batch with
  | error => simp [e,Except.map] at done
  | ok xs =>
    simp only [e,Except.map,Except.ok.injEq] at done
    subst t
    change (Joint.Init.lookup w s.workItem.2.entries).isSome
    have keep (k : Session.Ticket) : (Joint.Init.lookup w (s.visit k).2.entries).isSome :=
      Joint.Init.retained k.w w s.table.entries (.inr old)
    simp only [Session.workItem]
    (repeat' split) <;> first | exact old | apply keep

theorem advance_keeps {s t : Session} (n : Nat) (done : s.advance n = .ok t) (w : String)
    (old : (Joint.Init.lookup w s.table.entries).isSome) :
    (Joint.Init.lookup w t.table.entries).isSome := by
  induction n generalizing s with
  | zero =>
    simp [Session.advance] at done
    exact done ▸ old
  | succ n ih =>
    rw [Session.advance] at done
    cases e : s.one with
    | error => simp [e,Except.bind] at done
    | ok u =>
      rw [e] at done
      exact ih (s := u) done (one_keeps e w old)

#print axioms hit_unchanged
#print axioms one_keeps
#print axioms advance_keeps

def command (name : String) : IO Json := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"audit/joint/fixtures/{name}.json"))
  let views := (Key.items (Key.fld j "views")).zipIdx.map fun (v,i) =>
    v.setObjVal! "seat" (.str (toString i))
  return Json.mkObj [("audience",.str "joint"),("authorized",.bool true),
    ("views",toJson views),("work",toJson 1),("op",.str "open")]

def verify (before after : Json) : Except String Unit := do
  let (some a,ra) ← handle none before | throw "打开失败"
  let [hit] := a.saved | throw "提示缺项"
  let [item] := a.table.entries | throw "提示表大小"
  let .tested j _ root true := item.tree | throw "缺少成功树"
  let w := hit.writing
  unless w == item.writing && a.turn == 1 do throw "提示串"
  let (b,rb) ← a.run 1
  let ref ← examine true a.plan.q w (a.plan.q.budget 0)
  unless b.turn == 2 && b.table.entries.length == 1 && !ref.isEmpty &&
    b.saved.map Hit.path == (ref.reverse ++ [hit]).map Hit.path do throw "结构丢重"
  let start ← Session.start a.plan.q 1 []
  let (both,r) ← start.run 2
  unless both.saved.map Hit.path == b.saved.map Hit.path && (r.setObjVal! "boundary" (Key.fld ra "boundary")).compress == ra.compress &&
    Key.fld rb "results" == .arr #[] do throw "分批答复"
  let (c,_) ← b.run 1
  let bad :: _ := c.table.entries | throw "通用缺项"
  let .syntaxError _ := bad.tree | throw "坏串未保留"
  unless bad.writing == "" && c.turn == 3 do throw "通用地址"
  -- turn 2 与 8 分别取 writing 0 0 和 writing 0 1。
  let alias ← ({c with turn := 8}).one
  unless alias.turn == 9 && alias.table.entries.length == 2 do throw "重复原串地址"
  let dup ← ({c with initial := Family.ofList [j,j]}).one
  unless dup.turn == 4 && dup.table.entries.length == 2 &&
    dup.saved.map Hit.path == hit.path :: c.saved.map Hit.path do throw "重复提示位置"
  -- 下两次直接给 visit 合成票，仅比较原串，无需遍历巨大编码。
  let (_,u) := c.visit ⟨8,.tree false 0,w⟩
  let (_,v) := c.visit ⟨8,.tree false 0," " ++ w⟩
  unless u.entries.length == 2 && v.entries.length == 3 do throw "空格判同"
  let .invalid _ _ := Joint.Init.compute a.plan.q "{}" | throw "制作拒绝"
  let q := a.plan.q
  let other := {q with header := {q.header with days := q.header.days + 1}}
  let .tested _ _ _ false := Joint.Init.compute other w | throw "初见未隔离"
  let good : Report := {hit := some root}
  let err : Report := {failed := true}
  unless !(firstHit id [good,err]).failed && (firstHit id [err,good]).failed do
    throw "首中短路"
  for f in [Forest.join {states := [root]} {failed := true},
            Forest.join {failed := true} {states := [root]}] do
    let .error "正式原始边求值失败" := checked w j f | throw "森林吞错"
  let old := some b
  let app := (after.setObjVal! "op" (.str "append")).setObjVal! "version" (toJson 1)
  let views := (Key.items (Key.fld app "views")).map fun view =>
    let ms := Key.items (Key.fld view "messages")
    view.setObjVal! "messages" (toJson (ms ++ [toJson (("暗置",["甲","乙","丙"]) : Msg)]))
  let auto := (app.setObjVal! "mode" (.str "auto")).setObjVal! "views" (toJson views)
  let (some recd,mark) ← handle old auto | throw "记录丢失"
  unless recd.recorded.isSome && recd.turn == b.turn && recd.version == 1 &&
    recd.table.entries.length == 1 && Key.fld mark "status" == .str "recorded" do
    throw "记录改写搜索"
  unless !(handle (some recd) app).isOk do throw "回退记录"
  let more := Json.mkObj [("op",.str "more"),("version",toJson 1),("work",toJson 1)]
  let (some resumed,_) ← handle (some recd) more | throw "记录后续算"
  unless resumed.recorded.isSome && resumed.turn == 3 && resumed.table.entries.length == 2 do
    throw "续算丢记录"
  let (some tmp,reply) ← handle old (app.setObjVal! "mode" (.str "temporary")) | throw "临查"
  unless tmp.turn == 2 && tmp.version == 1 && tmp.table.entries.length == 1 &&
    Key.fld reply "temporary" == .bool true && Key.fld reply "version" == .null do throw "临查污染"
  let (some next,_) ← handle old app | throw "追加"
  unless next.version == 2 && next.table.entries.isEmpty && next.turn == 0 &&
    next.prior.length + 1 == b.saved.length do throw "旧锚点重新初始化"
  let (some reopened,_) ← handle (some c) before | throw "重开"
  unless reopened.version == 2 && reopened.table.entries.length == 1 do throw "重开继承"
  let denied := before.setObjVal! "authorized" (.bool false)
  let (some kept,msg) := request old denied.compress | throw "权限"
  unless Key.fld msg "status" == .str "invalid" && kept.turn == b.turn do throw "拒绝污染"
  let blocked := Session.blocked q 7 "冲突"
  let (same,msg) ← blocked.run 3
  unless same.table.entries.isEmpty && same.turn == 0 &&
    Key.fld msg "status" == .str "contradiction" do throw "冲突推进"

end Audit.InitCheck

def main : IO Unit := do
  IO.ofExcept (Audit.InitCheck.verify (← Audit.InitCheck.command "spent")
    (← Audit.InitCheck.command "same"))
  IO.println "初始化、逐页重数、错误顺序和协议隔离通过"
