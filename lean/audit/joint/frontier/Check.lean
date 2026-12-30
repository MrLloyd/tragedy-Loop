import Protagonist.Main
import Protagonist.Projection
import Protagonist.FrontierTrace

open Joint Lean Rule Machine
namespace Audit.Frontier

/-- 未发布的有效候选可能已生成，也可能必须沿真实未访边继续。
    这里的 startDeck 仅是数学上的取值，未访问的串以其原始根为种子。 -/
def Pending (s : Session) (x : Hit) : Prop :=
  x ∉ s.saved ∧ Json.parse x.writing = .ok x.candidate ∧
  ∃ r, Start s.plan.q x.candidate r ∧ exactView s.plan.q.target x.state = true ∧
    let d := Session.startDeck s.table.decks x.writing r
    x.state ∈ d.states ∨ Joint.Frontier.Good.Residual d x.state

theorem partition {s : Session} (ok : s.Covered) (x : Hit) :
    ValidHit s.plan.q x ↔ x ∈ s.saved ∨ Pending s x := by
  constructor
  · rintro ⟨p,r,start,reach,view⟩
    by_cases h : x ∈ s.saved
    · exact .inl h
    exact .inr ⟨h,p,r,start,view,((ok.store _ _ _ p start.1).partition _).mp reach⟩
  · rintro (mem | ⟨_,p,r,start,view,work⟩)
    · exact ok.sound _ mem
    exact ⟨p,r,start,((ok.store _ _ _ p start.1).partition _).mpr work,view⟩

/-- 不是仅有一个抽象续点存在，真实 run 后的版本和 Deck 满足同一不变量。 -/
theorem after_run {s t : Session} {n reply} (ok : s.Covered)
    (run : s.run n = .ok (t,reply)) (x : Hit) :
    ValidHit s.plan.q x ↔ x ∈ t.saved ∨ Pending t x := by
  obtain ⟨cov,plan,_⟩ := Session.run_covered ok run
  rw [← plan]
  exact partition cov x

theorem after_resume {s t u : Session} (ok : Session.Stored s.table.decks)
    (fresh : t.saved = []) (ready : t.reason = none) (res : s.resume t = .ok u)
    (x : Hit) : ValidHit t.plan.q x ↔ x ∈ u.saved ∨ Pending u x := by
  obtain ⟨cov,_,plan,_⟩ := Session.append_covered ok ready fresh res
  rw [← plan]
  exact partition cov x

/-- 正常 open 和成功解析后新建的计划只在空表上安装授权。 -/
theorem granted {s t : Session} {j : Json}
    (ok : s.Covered) (auth : installGrant j s = .ok t) :
    t.Covered ∧ t.plan = s.plan ∧ t.saved = s.saved ∧ t.turn = s.turn ∧
    t.version = s.version ∧ t.table.decks = [] ∧ t.table.grant.isSome = true := by
  cases eq : j.getObjValAs? String "audience" with
  | error _ => simp [installGrant,eq,Bind.bind,Except.bind] at auth
  | ok a =>
    cases e : permission j with
    | error _ => simp [installGrant,eq,e,Bind.bind,Except.bind] at auth
    | ok b =>
      simp only [installGrant,eq,e,Bind.bind,Except.bind] at auth
      split at auth
      · cases auth
        exact ⟨⟨ok.ready,ok.sound,fun _ _ _ _ h => Joint.Frontier.seed_good h,ok.past⟩,
          rfl,rfl,rfl,rfl,rfl,rfl⟩
      · contradiction

theorem opened {s t u : Session} {q v j work reply}
    (start : Session.start q v [] = .ok s) (auth : installGrant j s = .ok t)
    (run : t.run work = .ok (u,reply)) :
    u.Covered ∧ u.plan.q = q ∧ u.version = v ∧ t.saved = [] ∧ t.turn = 0 := by
  obtain ⟨init,plan,ver,blank,clock⟩ := Session.start_covered start
  obtain ⟨ct,pt,st,tt,vt,_⟩ := granted init auth
  obtain ⟨cu,pu,vu,_⟩ := Session.run_covered ct run
  refine ⟨cu,by rw [pu,pt,plan],?_,st.trans blank,tt.trans clock⟩
  exact vu.trans (vt.trans ver)

theorem main_entry : main = Joint.serve := rfl

end Audit.Frontier

#print axioms Audit.Frontier.partition
#print axioms Audit.Frontier.after_run
#print axioms Audit.Frontier.after_resume
#print axioms Audit.Frontier.main_entry
#print axioms Audit.Frontier.granted
#print axioms Audit.Frontier.opened
#print axioms Joint.request
#print axioms Joint.handle
#print axioms Joint.installGrant
#print axioms Joint.Session.visit
#print axioms Joint.Session.visit_ok
#print axioms Joint.Init.fetch_eq
#print axioms Joint.Init.carried
#print axioms Joint.Init.stable
#print axioms Joint.Frontier.Good.partition
#print axioms Joint.Frontier.Good.wave_more
#print axioms Joint.Frontier.Good.pump_more
#print axioms Joint.Frontier.Good.pump_good
#print axioms Joint.Frontier.Good.complete
#print axioms Joint.Frontier.runPump
#print axioms Joint.Frontier.stopped
#print axioms Joint.FrontierCut.at_iff
#print axioms Joint.FrontierCut.root_iff
#print axioms Joint.FrontierCut.recognized
#print axioms Joint.FrontierCut.unchanged
#print axioms Joint.FrontierCut.nearest
#print axioms Joint.FrontierTrace.counted
#print axioms Joint.FrontierTrace.resumed
#print axioms Joint.FrontierTrace.advanced
#print axioms Joint.FrontierTrace.Trace.of_run
#print axioms Joint.FrontierTrace.Trace.balance
#print axioms Joint.FrontierTrace.Trace.once
#print axioms Joint.FrontierTrace.Trace.no_replay
#print axioms Joint.late_iff
