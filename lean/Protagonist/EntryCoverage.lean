import Protagonist.Projection
import Protagonist.ScheduleProtocol

/-! 从 serve 实际迭代的 request 开始。任意历史前缀容许冲突、临查、拒收、
    自动记录、追加和重开，最后一个正常版本固定后量化每个原串与原始步序。 -/
namespace Joint.EntryCoverage
open Lean Rule Machine ScheduleProtocol

def Live (s : Session) := Session.Stored s.table.decks ∧ (s.reason = none → s.Covered)
def Safe (m : Memory) := ∀ s, m = some s → Live s

theorem fresh {s} (f : Fresh s) : Live s := by
  have store : Session.Stored s.table.decks := by
    rw [f.roots]
    exact fun _ _ _ _ h => Frontier.seed_good h
  refine ⟨store,fun ready => ⟨ready,by simp [f.saved],store,?_⟩⟩
  simp [f.turn]

theorem resumed {s t u : Session} (old : Live s) (f : Fresh t)
    (e : s.resume t = .ok u) : Live u := by
  unfold Session.resume at e
  split at e
  · rename_i ext
    cases e
    refine ⟨old.1,?_⟩
    intro ready
    exact (Session.append_covered old.1 (t := t) ready f.saved
      (by simp [Session.resume,ext] : s.resume t = .ok (s.inheritFrom t ext))).1
  · contradiction

theorem ran {s t : Session} (pre : Live s) {n reply}
    (e : s.run n = .ok (t,reply)) : Live t := by
  cases h : s.reason with
  | none =>
    have base := (Session.run_covered (pre.2 h) e).1
    exact ⟨base.store,fun _ => base⟩
  | some _ =>
    simp only [Session.run,h,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at e
    exact e.1 ▸ pre

theorem after {m j u} (pre : Safe m) (change : Change m j u) : Safe u := by
  cases change with
  | kept => exact pre
  | recorded s q e =>
    rintro t eq
    cases eq
    have b := pre s e
    exact ⟨b.1,fun ok => Session.record_covered (b.2 ok) q⟩
  | more s t _ _ e _ _ run =>
    rintro a eq
    cases eq
    exact ran (pre s e) run
  | opened _ _ _ _ f _ _ _ run =>
    rintro a eq
    cases eq
    exact ran (fresh f) run
  | append s _ _ _ _ _ e f _ _ _ res run =>
    rintro a eq
    cases eq
    exact ran (resumed (pre s e) f res) run

def feed (m : Memory) (lines : List String) :=
  lines.foldl (fun old line => (request old line).1) m

theorem requests {m : Memory} (pre : Safe m) (lines : List String) :
    Safe (feed m lines) := by
  induction lines generalizing m with
  | nil => exact pre
  | cons line tail ih =>
    apply ih
    cases e : Json.parse line with
    | ok j => exact after pre (request_change m e)
    | error => simpa [request,e,Bind.bind,Except.bind,reject] using pre

theorem live {lines s} (e : feed none lines = some s) (ready : s.reason = none) :
    s.Covered := (requests (m := none) (by intro t h; contradiction) lines s e).2 ready

/-- 只要求传输确实读回原字段，不给 Json.parse 的 partial 核心假设公理。 -/
def More (s : Session) (line : String) (n : Nat) : Prop :=
  ∃ j, Json.parse line = .ok j ∧ j.getObjValAs? String "op" = .ok "more" ∧
    j.getObjValAs? Nat "work" = .ok n ∧ 0 < n ∧
    objFields j ["op","work","version"] = .ok () ∧ versioned (some s) j = .ok s

theorem more {s line n} (m : More s line n) :
    request (some s) line = commit (some s) (s.run n) := by
  obtain ⟨j,p,o,w,pos,f,v⟩ := m
  simp [request,p,handle,o,w,pos,f,v,Bind.bind,Except.bind,pure,Except.pure]

theorem run_total {s : Session} (ok : s.Covered) (n : Nat) :
    ∃ t reply, s.run n = .ok (t,reply) := by
  obtain ⟨t,e,_⟩ := Session.advance_ok ok n
  simp [Session.run,ok.ready,e,Bind.bind,Except.bind,pure,Except.pure]

theorem reply {lines s line n} (e : feed none lines = some s) (ready : s.reason = none)
    (m : More s line n) :
    ∃ t : Session, ∃ batch : List Hit, request (some s) line = (some t,Json.mkObj [
      ("version",toJson s.version),("status",.str "partial"),
      ("results",toJson (batch.map Hit.wire)),("complete",.bool false)]) ∧
      (batch.map Hit.key).Nodup ∧
      (∀ k, k ∈ batch.map Hit.key ↔ k ∉ s.keys ∧ k ∈ t.keys) ∧
      (∀ x ∈ batch, ValidHit s.plan.q x) := by
  have base := live e ready
  obtain ⟨t,r,run⟩ := run_total base n
  obtain ⟨batch,hr,ok⟩ := report_iff base run
  exact ⟨t,batch,by rw [more m,run,hr]; rfl,ok⟩

/-- 任意持续的正常正额度 more 实线。各次可选不同工作量。 -/
structure Continuation (s : Session) where
  state : Nat → Session
  line : Nat → String
  work : Nat → Nat
  start : state 0 = s
  accepted : ∀ i, More (state i) (line i) (work i)
  step : ∀ i, (request (some (state i)) (line i)).1 = some (state (i+1))

namespace Continuation
variable {s : Session} (a : Continuation s)

def spent : Nat → Nat
  | 0 => 0
  | i+1 => spent i + a.work i

theorem steps (base : s.Covered) (i : Nat) :
    (a.state i).Covered ∧ i ≤ a.spent i ∧ s.advance (a.spent i) = .ok (a.state i) := by
  induction i with
  | zero => rw [a.start]; exact ⟨base,Nat.zero_le _,rfl⟩
  | succ i ih =>
    obtain ⟨t,r,run⟩ := run_total ih.1 (a.work i)
    have step := a.step i
    rw [more (a.accepted i),run] at step
    have eq : t = a.state (i+1) := Option.some.inj step
    subst t
    have next : a.spent (i+1) = a.spent i + a.work i := rfl
    refine ⟨(Session.run_covered ih.1 run).1,?_,?_⟩
    · obtain ⟨_,_,_,_,pos,_⟩ := a.accepted i
      rw [next]
      exact Nat.add_le_add ih.2.1 pos
    · rw [next,Session.advance_add,ih.2.2]
      simp only [Except.bind,← Session.run_steps ih.1.ready,run]
      rfl

theorem exact_history (base : s.Covered) (w : String) (r : List Label) :
    (∃ i, ∃ x ∈ (a.state i).saved, x.writing = w ∧ x.path = r) ↔
    OriginalHistory s.plan.q w r := by
  constructor
  · rintro ⟨i,x,hx,hw,hr⟩
    obtain ⟨t,r',run⟩ := run_total base (a.spent i)
    have eq := (a.steps base i).2.2
    rw [← Session.run_steps base.ready,run] at eq
    have same : t = a.state i := Except.ok.inj eq
    exact (per_history base w r).mp ⟨_,_,_,run,x,same.symm ▸ hx,hw,hr⟩
  · rintro ⟨j,root,u,parsed,init,path,view⟩
    let x : Hit := ⟨w,j,u⟩
    have valid : ValidHit s.plan.q x := ⟨parsed,root,init,replay_reach path,view⟩
    obtain ⟨i,_,later⟩ := Session.eventual_hit base valid
    obtain ⟨_,le,adv⟩ := a.steps base i
    obtain ⟨t,_,e,mem⟩ := later _ le
    rw [← Session.run_steps base.ready,e] at adv
    have same : t = a.state i := Except.ok.inj adv
    exact ⟨i,x,same ▸ mem,rfl,restore_path init path⟩

end Continuation

theorem actual {lines s} (e : feed none lines = some s) (ready : s.reason = none)
    (a : Continuation s) (w : String) (r : List Label) :
    (∃ i, ∃ x ∈ (a.state i).saved, x.writing = w ∧ x.path = r) ↔
    OriginalHistory s.plan.q w r :=
  a.exact_history (live e ready) w r

theorem same_history {lines fresh s t} (e : feed none lines = some s) (f : feed none fresh = some t)
    (rs : s.reason = none) (rt : t.reason = none) (q : s.plan.q = t.plan.q)
    (a : Continuation s) (b : Continuation t) (w : String) (r : List Label) :
    (∃ i, ∃ x ∈ (a.state i).saved, x.writing = w ∧ x.path = r) ↔
      ∃ i, ∃ x ∈ (b.state i).saved, x.writing = w ∧ x.path = r := by
  rw [actual e rs,actual f rt,q]

end Joint.EntryCoverage
