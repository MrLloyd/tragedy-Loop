import Protagonist.Protocol

namespace Audit.SessionCheck
open Joint Lean Joint.StepReuse.Traversal

/-- 与 IntakeCheck.authorized 定义相同。使用原始授权字段，不从受众补许可。 -/
def Authorized (j : Json) (q : Query) :=
  ∃ allow, j.getObjValAs? String "audience" = .ok q.audience ∧
    Joint.permission j = .ok allow ∧ seatsFor q.audience allow = .ok (q.target.map View.seat)

theorem install_ok {s : Session} {j : Json} (h : Authorized j s.plan.q) :
    ∃ g : s.plan.Grant, installGrant j s =
      .ok {s with table := {grant := some g}} ∧
      Joint.permission j = .ok g.val := by
  obtain ⟨b,a,p,e⟩ := h
  refine ⟨⟨b,e⟩,?_,p⟩
  simp only [installGrant,a,p,Bind.bind,Except.bind]
  split
  · rfl
  · rename_i no
    exact absurd ⟨True.intro,by rw [e]; rfl⟩ no

theorem start_query {q v xs s} (h : Session.start q v xs = .ok s) :
    s.plan.q = q ∧ s.version = v ∧ s.table.consumed = 0 ∧ s.prior = xs := by
  cases p : prepare q.rankedSeed with
  | error => simp [Session.start,makePlan,p,Bind.bind,Except.bind] at h
  | ok plans =>
    simp only [Session.start,makePlan,p,Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq] at h
    subst s
    exact ⟨rfl,rfl,rfl,rfl⟩

structure Snapshot where
  plan : Joint.Plan
  version : Nat
  grant : Option plan.Grant
  trial : StepReuse.Trial (plan.scope version grant)

def snap (s : Session) : Snapshot := ⟨s.plan,s.version,s.table.grant,s.table.trial⟩

inductive Linked : Snapshot → Snapshot → Prop where
  | mk {p : Joint.Plan} {v : Nat} {g : Option p.Grant}
      {t u : StepReuse.Trial (p.scope v g)} (h : Calls t u) :
      Linked ⟨p,v,g,t⟩ ⟨p,v,g,u⟩

theorem Linked.trans {x y z} (a : Linked x y) (b : Linked y z) : Linked x z := by
  cases a with
  | mk h => cases b with
    | mk i => exact .mk (.seq h i)

def next (s : Session) (w : s.Work) : Snapshot :=
  ⟨s.plan,s.version,w.2.grant,w.2.trial⟩

theorem work_link (s : Session) : Linked (snap s) (next s s.workItem) := by
  have visit (k : Session.Ticket) :
      Linked (snap s) (next s (s.visit k)) :=
    .mk (s.dispatch k (Joint.Init.fetch k.w s.table.entries).1.val.result).property.2
  simp only [Session.workItem]
  split
  · rename_i x _ _
    exact .mk (full x.writing x.state (s.plan.q.budget 0) s.table.trial
      (.prior s.table.consumed)).property.2
  · (repeat' split) <;> first | with_reducible apply visit | exact .mk (.nil _)

theorem one_link {s t : Session} (ok : s.one = .ok t) :
    Linked (snap s) (snap t) ∧
    t.table.consumed + t.prior.length = s.table.consumed + s.prior.length := by
  rw [Session.one_eq] at ok
  cases e : s.batch with
  | error => simp [e,Except.map] at ok
  | ok xs =>
    simp only [e,Except.map,Except.ok.injEq] at ok
    subst t
    refine ⟨work_link s,?_⟩
    change s.workItem.2.consumed + (s.prior.drop 1).length = _
    cases he : s.prior with
    | cons => simp [Session.workItem,he,Session.priorItem]; omega
    | nil =>
      simp only [Session.workItem,he]
      (repeat' split) <;> rfl

theorem advance_link {s t : Session} {n} (ok : s.advance n = .ok t) :
    Linked (snap s) (snap t) ∧
    t.table.consumed + t.prior.length = s.table.consumed + s.prior.length := by
  induction n generalizing s with
  | zero => cases ok; exact ⟨.mk (.nil _),rfl⟩
  | succ n ih =>
    rw [Session.advance] at ok
    cases e : s.one with
    | error => simp [e,Except.bind] at ok
    | ok u =>
      rw [e] at ok
      obtain ⟨a,b⟩ := one_link e
      obtain ⟨c,d⟩ := ih (s := u) ok
      exact ⟨a.trans c,d.trans b⟩

theorem run_link {s t : Session} {n j} (ok : s.run n = .ok (t,j)) :
    Linked (snap s) (snap t) ∧
    t.table.consumed + t.prior.length = s.table.consumed + s.prior.length := by
  cases e : s.reason with
  | some =>
    simp [Session.run,e,Bind.bind,Except.bind,pure,Except.pure] at ok
    rw [← ok.1]
    exact ⟨.mk (.nil _),rfl⟩
  | none =>
    cases a : s.advance n with
    | error => simp [Session.run,e,a,Bind.bind,Except.bind,pure,Except.pure] at ok
    | ok u =>
      simp [Session.run,e,a,Bind.bind,Except.bind,pure,Except.pure] at ok
      rw [← ok.1]
      exact advance_link a

theorem real_chain {s t : Session} (h : Linked (snap s) (snap t)) (k : StepReuse.Key) :
    ∃ u : StepReuse.Trial (s.plan.scope s.version s.table.grant),
      snap t = ⟨s.plan,s.version,s.table.grant,u⟩ ∧
      ∃ n, StepReuse.Chain k s.table.trial n u ∧
        n ≤ (if (StepReuse.lookup s.table.trial k).isSome then 0 else 1) := by
  generalize snap t = y at *
  cases h with
  | mk calls =>
    obtain ⟨n,h⟩ := calls.extendScope k (.stop _)
    exact ⟨_,rfl,n,h,StepReuse.onceScope _ _ h⟩

/-- 从真实成功的任意多批 run 取出连续的后表，不对失败合批。 -/
inductive Batches : Session → Session → Prop where
  | nil (s) : Batches s s
  | step {s u t : Session} {n j} : s.run n = .ok (u,j) → Batches u t → Batches s t

theorem batches_link {s t} (h : Batches s t) :
    Linked (snap s) (snap t) ∧
    t.table.consumed + t.prior.length = s.table.consumed + s.prior.length := by
  induction h with
  | nil => exact ⟨.mk (.nil _),rfl⟩
  | step ok _ ih =>
    have a := run_link ok
    exact ⟨a.1.trans ih.1,ih.2.trans a.2⟩

theorem absolute {q v xs s t} (start : Session.start q v xs = .ok s)
    (g : s.plan.Grant) (h : Batches {s with table := {grant := some g}} t) :
    t.table.consumed + t.prior.length = xs.length := by
  rw [(batches_link h).2]
  change 0 + s.prior.length = _
  rw [(start_query start).2.2.2,Nat.zero_add]

theorem projected {s : Session} (g : s.plan.Grant) (n : Nat) :
    (({s with table := {grant := some g}} : Session).run n).map (fun (t,j) => (t.strip,j)) =
    (s.run n).map (fun (t,j) => (t.strip,j)) := by
  rw [Session.run_strip, Session.run_strip]
  rfl

#print axioms install_ok
#print axioms absolute
#print axioms real_chain
#print axioms batches_link
#print axioms projected
#print axioms Session.one_strip
#print axioms Session.advance_strip
#print axioms Session.run_strip
#print axioms Session.priorItem_eq
#print axioms Session.visit_eq
#print axioms Session.workItem_eq
#print axioms Session.one_eq

def command (name : String) : IO Json := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"audit/joint/fixtures/{name}.json"))
  let views := (Key.items (Key.fld j "views")).zipIdx.map fun (v,i) =>
    v.setObjVal! "seat" (.str (toString i))
  return Json.mkObj [("audience",.str "joint"),("authorized",.bool true),
    ("views",toJson views),("work",toJson 1),("op",.str "open")]

def more (v n : Nat) :=
  Json.mkObj [("op",.str "more"),("work",toJson n),("version",toJson v)]

def send (old : Memory) (j : Json) (status := "partial") : Except String Session := do
  let (some s,r) := request old j.compress | throw "丢失会话"
  unless Key.fld r "status" == .str status do throw s!"预期 {status}，得到 {r.compress}"
  return s

def tickets (s : Session) :=
  s.table.trial.newest.map fun e => (e.2.address.source,e.2.address.position,e.2.miss)

def verify (before after : Json) : Except String Unit := do
  let p ← send none before
  let [x] := p.saved | throw "提示命中"
  unless (p.table.grant.map Subtype.val == some true && !(tickets p).isEmpty &&
      (tickets p).all fun e => e.1 == .hint && e.2.1 == 0) do throw "提示票或授权"
  let f ← send (some p) (more 1 1)
  let fs := (tickets f).take ((tickets f).length - (tickets p).length)
  unless fs.any (fun e => !e.2.2) && fs.all (fun e => e.1 == .structured && e.2.1 == 1) &&
      f.saved.length ≥ 2 do throw "结构未复用提示"
  let both ← send none (before.setObjVal! "work" (toJson 2))
  unless tickets both == tickets f && both.saved.map Hit.path == f.saved.map Hit.path do
    throw "两批与合批不同"
  let u ← send (some f) (more 1 1)
  unless u.turn == 3 && tickets u == tickets f && u.table.entries.length == 2 do
    throw "通用坏串"
  -- 可解析原串直接交给 visit。真实 turn 2 只取空串。
  let raw := (u.visit ⟨2,.tree false 1,x.writing⟩).2
  let rs := raw.trial.newest.take (raw.trial.newest.length - (tickets u).length)
  unless rs.any (fun e => !e.2.miss) &&
      rs.all (fun e => e.2.address.source == .raw && e.2.address.position == 2) do
    throw "原域票"
  let app := (after.setObjVal! "op" (.str "append")).setObjVal! "version" (toJson 1)
  for j in [app.setObjVal! "authorized" (.bool false),more 2 1] do
    let kept ← send (some f) j "invalid"
    unless tickets kept == tickets f && kept.version == 1 do throw "拒绝污染"
  let tmp ← send (some f) (app.setObjVal! "mode" (.str "temporary"))
  unless tickets tmp == tickets f && tmp.version == 1 do throw "临查污染"
  let a ← send (some f) app
  let b ← send (some a) (more 2 1)
  let bs := (tickets b).take ((tickets b).length - (tickets a).length)
  unless a.version == 2 && a.turn == 0 && a.table.consumed == 1 &&
      (tickets a).any (fun e => e.2.2) &&
      (tickets a).all (fun e => e.1 == .prior && e.2.1 == 0) &&
      b.table.consumed == 2 && b.prior.length + 2 == f.saved.length &&
      !bs.isEmpty && bs.all (fun e => e.1 == .prior && e.2.1 == 1) do throw "追加编号"
  let reopened ← send (some b) before
  unless reopened.version == 3 && tickets reopened == tickets p do throw "重开污染"
  -- 构造错误控制点，只检验第二项失败时首项和私有表同时撤销。
  let frame : Machine.Control.Frame := ⟨"",[]⟩
  let bad := {x with state := {x.state with pc := .live (.resume frame frame) []}}
  let seed := {p with prior := [x,bad]}
  let first ← send (some seed) (more 1 1)
  unless (tickets first).length > (tickets p).length do throw "首项未试算"
  let back ← send (some seed) (more 1 2) "failed"
  unless tickets back == tickets seed && back.prior.length == 2 &&
      back.table.consumed == 0 do throw "失败污染"

end Audit.SessionCheck

def main : IO Unit := do
  IO.ofExcept (Audit.SessionCheck.verify (← Audit.SessionCheck.command "spent")
    (← Audit.SessionCheck.command "same"))
  IO.println "四路、跨批复用、版本、授权、临查与失败回滚通过"
