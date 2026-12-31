import Protagonist.ScheduleRecovery

/-! 按正式 handle 和 request 的返回分解成功提交。新会话和追加时的旧会话
    分开处理。临查、拒收、失败均不对正式恢复队列扣账。 -/
namespace Joint.ScheduleProtocol
open Lean

def mode (j : Json) : Except String String :=
  if (j.getObjVal? "mode").isOk then j.getObjValAs? String "mode" else pure "normal"

structure AtStart (s : Session) : Prop where
  saved : s.saved = []
  prior : s.prior = []
  rest : s.recovery = []
  turn : s.turn = 0
  roots : s.table.decks = []
  entries : s.table.entries = []
  rejected : s.table.rejected = []
  deferred : s.table.deferred = []
  consumed : s.table.consumed = 0

  source : (∃ q, makePlan q = .ok s.plan) ∨ s.plan.plans = []

/-- 新建及追加的正常计划必须来自实际受理，冲突计划没有候选页。
    授权来自 installGrant，独立于后续请求成功与否。 -/
structure Fresh (s : Session) : Prop extends AtStart s where
  authorized : Nonempty s.plan.Grant

theorem Fresh.backed {s} (h : Fresh s) : s.Backed :=
  ⟨by simp [h.saved],by simp [h.prior]⟩

private theorem bind_ok {α β} {m : Except String α} {f : α → Except String β} {x}
    (ok : (m >>= f) = .ok x) : ∃ a, m = .ok a ∧ f a = .ok x := by
  cases m with
  | error => cases ok
  | ok a => exact ⟨a,rfl,ok⟩

private theorem ite_ok {α} {p : Prop} [Decidable p] {a b : Except String α} {x}
    (ok : (if p then a else b) = .ok x) :
    (p ∧ a = .ok x) ∨ (¬p ∧ b = .ok x) := by
  split at ok
  · exact .inl ⟨by assumption,ok⟩
  · exact .inr ⟨by assumption,ok⟩

private theorem branch_ok {α β} {p : Prop} [Decidable p]
    {a b : Except String α} {f : α → Except String β} {x}
    (ok : (if p then a >>= f else b >>= f) = .ok x) :
    ∃ v, (if p then a else b) = .ok v ∧ f v = .ok x := by
  split at ok
  · rename_i h
    rw [if_pos h]
    exact bind_ok ok
  · rename_i h
    rw [if_neg h]
    exact bind_ok ok

private theorem audience_ok {p : Prop} [Decidable p] {views : Except String (List Json)}
    {x : Reply} {k : Except String Reply}
    (ok : (if p then views >>= fun vs =>
      if vs.all (fun v => (v.getObjVal? "seat").isOk) then k
      else .error "联合列需要显式席号" else k) = .ok x) : k = .ok x := by
  rcases ite_ok ok with ⟨_,joint⟩ | ⟨_,other⟩
  · obtain ⟨_,_,check⟩ := bind_ok joint
    split at check
    · exact check
    · contradiction
  · exact other

variable {s t u : Session} {old : Memory} {j : Json}

theorem start_fresh {q v} (ok : Session.start q v [] = .ok s) : AtStart s := by
  unfold Session.start at ok
  obtain ⟨_,made,ok⟩ := bind_ok ok
  cases ok
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,.inl ⟨q,made⟩⟩

theorem grant_fresh (f : AtStart s) (ok : installGrant j s = .ok t) : Fresh t := by
  unfold installGrant at ok
  obtain ⟨a,_,ok⟩ := bind_ok ok
  obtain ⟨allow,_,ok⟩ := bind_ok ok
  split at ok
  · rename_i h
    cases ok
    refine ⟨⟨f.saved,f.prior,f.rest,f.turn,rfl,rfl,rfl,rfl,rfl,f.source⟩,⟨⟨allow,?_⟩⟩⟩
    change seatsFor s.plan.q.audience allow = .ok (s.plan.q.target.map View.seat)
    rw [← h.1]
    have e := h.2
    cases he : seatsFor a allow <;> simp [he,Except.toOption] at e
    exact congrArg Except.ok e
  · cases ok

private theorem old_base (ok : versioned old j = .ok s) : old = some s := by
  cases old with
  | none => cases ok
  | some t =>
    unfold versioned at ok
    obtain ⟨v,_,ok⟩ := bind_ok ok
    split at ok <;> cases ok
    rfl

private theorem some_old {base : Memory}
    (ok : some <$> versioned old j = .ok base) : base = old ∧ ∃ s, old = some s := by
  cases h : versioned old j with
  | error _ => rw [h] at ok; cases ok
  | ok t =>
    rw [h] at ok
    cases ok
    exact ⟨(old_base h).symm,t,old_base h⟩

def Valid (m : Memory) := ∀ s, m = some s → s.Backed

inductive Change (old : Memory) (j : Json) : Memory → Prop where
  | kept : Change old j old
  | recorded (s q) (oldOK : old = some s) (auto : mode j = .ok "auto") :
      Change old j (some {s with recorded := some q})
  | more (s t work reply) (oldOK : old = some s)
      (op : j.getObjValAs? String "op" = .ok "more")
      (amount : j.getObjValAs? Nat "work" = .ok work)
      (run : s.run work = .ok (t,reply)) : Change old j (some t)
  | opened (s t work reply) (fresh : Fresh s)
      (op : j.getObjValAs? String "op" = .ok "open")
      (amount : j.getObjValAs? Nat "work" = .ok work)
      (normal : mode j ≠ .ok "temporary")
      (run : s.run work = .ok (t,reply)) : Change old j (some t)
  | append (s next current t work reply) (oldOK : old = some s) (fresh : Fresh next)
      (op : j.getObjValAs? String "op" = .ok "append")
      (amount : j.getObjValAs? Nat "work" = .ok work)
      (normal : mode j ≠ .ok "temporary")
      (resume : s.resume next = .ok current)
      (run : current.run work = .ok (t,reply)) : Change old j (some t)

private theorem committed (computation : Except String (Session × Json))
    (works : ∀ t r, computation = .ok (t,r) → Change old j (some t)) :
    Change old j (commit old computation).1 := by
  cases computation with
  | error => exact .kept
  | ok ans => exact works _ _ rfl

private theorem no_temp {m : String} (val : mode j = .ok m) (neq : ¬ (m == "temporary") = true) :
    mode j ≠ .ok "temporary" := by
  rw [val]
  simp_all

theorem handle_change {ans : Reply} (ok : handle old j = .ok ans) : Change old j ans.1 := by
  unfold handle at ok
  obtain ⟨op,eq,ok₁⟩ := bind_ok ok
  obtain ⟨work,amount,ok₂⟩ := bind_ok ok₁
  clear ok ok₁
  rcases ite_ok ok₂ with ⟨_,workOK⟩ | ⟨_,bad⟩
  case inr.intro => cases bad
  clear ok₂
  rcases ite_ok workOK with ⟨isMore,more⟩ | ⟨_,rest⟩
  · obtain ⟨_,_,h⟩ := bind_ok more
    obtain ⟨t,ver,res⟩ := bind_ok h
    cases res
    rw [beq_iff_eq.mp isMore] at eq
    exact committed _ fun _ _ run => .more _ _ _ _ (old_base ver) eq amount run
  clear workOK
  rcases ite_ok rest with ⟨allowed,check⟩ | ⟨_,bad⟩
  case inr.intro => cases bad
  obtain ⟨_,_,step⟩ := bind_ok check
  obtain ⟨_,_,fields⟩ := bind_ok step
  obtain ⟨m,mEq,mOk⟩ := branch_ok fields
  change mode j = .ok m at mEq
  rcases ite_ok mOk with ⟨_,good⟩ | ⟨_,bad⟩
  case inr.intro => cases bad
  clear rest check step fields mOk
  rcases ite_ok good with ⟨app,base⟩ | ⟨no,base⟩
  · clear good
    rw [beq_iff_eq.mp app] at eq
    obtain ⟨prev,ver,query⟩ := bind_ok base
    clear base
    obtain ⟨rfl,s,h⟩ := some_old ver
    subst prev
    obtain ⟨_,_,audience⟩ := bind_ok query
    obtain ⟨_,_,after⟩ := bind_ok (audience_ok audience)
    obtain ⟨parsed,_,finish⟩ := bind_ok after
    clear query audience after
    cases parsed
    case outside => cases finish; exact .kept
    all_goals
      rcases ite_ok finish with ⟨_,ext⟩ | ⟨_,bad⟩
      case inr.intro => cases bad
      rcases ite_ok ext with ⟨auto,record⟩ | ⟨_,process⟩
      · cases record
        simp only [Bool.and_eq_true,beq_iff_eq] at auto
        exact .recorded _ _ rfl (auto.1.1.1 ▸ mEq)
      clear finish ext
      dsimp only at process
      rcases ite_ok process with ⟨_,temp⟩ | ⟨nt,publish⟩
      · cases temp; exact .kept
      cases publish
      apply committed
      intro t reply run
      obtain ⟨initial,started,post⟩ := bind_ok run
      have f : AtStart initial := by
        first
        | exact start_fresh started
        | cases started; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,.inr rfl⟩
      obtain ⟨grant,granted,post⟩ := bind_ok post
      obtain ⟨current,resumed,done⟩ := bind_ok post
      exact .append _ _ _ _ _ _ rfl (grant_fresh f granted) eq amount (no_temp mEq nt) resumed done
  · clear good
    have opening : op = "open" := by
      simp only [Bool.or_eq_true] at allowed
      exact beq_iff_eq.mp (allowed.resolve_right no)
    rw [opening] at eq
    obtain ⟨prev,ver,query⟩ := bind_ok base
    clear base
    cases ver
    obtain ⟨_,_,audience⟩ := bind_ok query
    obtain ⟨_,_,after⟩ := bind_ok (audience_ok audience)
    obtain ⟨parsed,_,finish⟩ := bind_ok after
    clear query audience after
    cases parsed
    case outside => cases finish; exact .kept
    all_goals
      dsimp only at finish
      rcases ite_ok finish with ⟨_,temp⟩ | ⟨nt,publish⟩
      · cases temp; exact .kept
      cases publish
      apply committed
      intro t reply run
      obtain ⟨initial,started,post⟩ := bind_ok run
      have f : AtStart initial := by
        first
        | exact start_fresh started
        | cases started; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,.inr rfl⟩
      obtain ⟨grant,granted,post⟩ := bind_ok post
      obtain ⟨current,fresh,done⟩ := bind_ok post
      cases fresh
      exact .opened _ _ _ _ (grant_fresh f granted) eq amount (no_temp mEq nt) done

theorem run_account {n reply} (ok : s.run n = .ok (t,reply)) :
    (s.reason = none ∧ Session.Paid s t n ∧ Session.Retains s t) ∨
    (s.reason ≠ none ∧ t = s) := by
  cases reason : s.reason with
  | some why =>
    simp only [Session.run,reason,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at ok
    exact .inr ⟨by simp,ok.1.symm⟩
  | none =>
    refine .inl ⟨rfl,Session.run_paid reason ok,?_⟩
    cases step : s.advance n with
    | error => simp [Session.run,reason,step,Bind.bind,Except.bind,pure,Except.pure] at ok
    | ok u =>
      simp only [Session.run,reason,step,Bind.bind,Except.bind,pure,Except.pure,
        Except.ok.injEq,Prod.mk.injEq] at ok
      exact ok.1 ▸ Session.advance_retains step

theorem run_backed {n reply} (base : s.Backed) (ok : s.run n = .ok (t,reply)) :
    t.Backed := by
  rcases run_account ok with ⟨_,_,keep⟩ | ⟨_,rfl⟩
  · exact keep.backed base
  · exact base

theorem Change.valid {next} (h : Change old j next) (base : Valid old) : Valid next := by
  cases h with
  | kept => exact base
  | recorded s q mem _ =>
    rintro t e; cases e
    exact (base _ mem).record q
  | more s t work reply mem _ _ run =>
    rintro u e; cases e
    exact run_backed (base _ mem) run
  | opened s t work reply fresh _ _ _ run =>
    rintro u e; cases e
    exact run_backed fresh.backed run
  | append s next current t work reply mem fresh _ _ _ resume run =>
    rintro u e; cases e
    exact run_backed ((base _ mem).resume fresh.saved resume).1 run

theorem request_invalid (m : Memory) {line why}
    (failed : Json.parse line >>= handle m = .error why) : (request m line).1 = m := by
  rw [request,failed]
  rfl

theorem request_change (m : Memory) {line j} (parsed : Json.parse line = .ok j) :
    Change m j (request m line).1 := by
  simp only [request,parsed,Bind.bind,Except.bind]
  cases ok : handle m j with
  | error => exact .kept
  | ok => exact handle_change ok

theorem request_temporary (m : Memory) {line j} (parsed : Json.parse line = .ok j)
    (query : j.getObjValAs? String "op" ≠ .ok "more") (temp : mode j = .ok "temporary") :
    (request m line).1 = m := by
  generalize e : (request m line).1 = next
  have h := request_change m parsed
  rw [e] at h
  cases h with
  | kept => rfl
  | recorded _ _ _ auto => simp [temp] at auto
  | more _ _ _ _ _ op _ _ => exact False.elim (query op)
  | opened _ _ _ _ _ _ _ normal _ => exact False.elim (normal temp)
  | append _ _ _ _ _ _ _ _ _ _ normal _ _ => exact False.elim (normal temp)

theorem request_valid {m : Memory} (base : Valid m) (line : String) :
    Valid (request m line).1 := by
  cases eq : Json.parse line with
  | ok => exact (request_change m eq).valid base
  | error => simpa [request,eq,Bind.bind,Except.bind,reject] using base

theorem requests_valid {m : Memory} (base : Valid m) (lines : List String) :
    Valid (lines.foldl (fun old line => (request old line).1) m) := by
  induction lines generalizing m with
  | nil => exact base
  | cons x xs ih => exact ih (request_valid base x)

/-- 从真实空会话出发的任意输入前缀，其优先段无失去前沿的串。
    因而再次追加按现有 resumeOrder 取整段，无需补排任何额外原串。 -/
theorem live_resume (lines : List String)
    (live : lines.foldl (fun old line => (request old line).1) none = some s)
    (resumed : s.resume t = .ok u) :
    s.prior ⊆ u.prior ∧ ∀ w, w ∈ u.prior ↔ w ∈ s.roots := by
  have base := requests_valid (m := none) (by intro x h; contradiction) lines s live
  rw [(Session.resume_recovery resumed).2.2.2.1]
  constructor
  · intro w hw
    exact (s.resumeOrder_iff w).mpr (.inr (base.strings hw))
  · intro w
    rw [s.resumeOrder_iff]
    exact ⟨fun h => h.elim (fun x => base.hits x) id,Or.inr⟩

end Joint.ScheduleProtocol
