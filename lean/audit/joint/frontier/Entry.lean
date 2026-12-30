import Protagonist.FrontierTrace
import Protagonist.Projection

/-! 沿真实协议的提交路径检查前沿继承。只考察已建立会话、未重开时的持续工作。
    临查只借用副本，失败或拒绝不向正式会话记账。 -/
namespace Joint.FrontierEntry
open Lean FrontierTrace

/-- 冲突版本不发布，仍要保存跨版本前沿不变式。 -/
def Safe (s : Session) : Prop :=
  Session.Stored s.table.decks ∧ (s.reason = none → s.Covered)

structure Linked (s t : Session) : Prop where
  safe : Safe s → Safe t
  trace : ∀ w k, ∃ r e, Trace s t w k r e

variable {s t u : Session}

theorem Linked.refl (s : Session) : Linked s s :=
  ⟨id,fun w k => ⟨0,0,.refl s w k⟩⟩

theorem Linked.trans (a : Linked s t) (b : Linked t u) : Linked s u := by
  refine ⟨b.safe ∘ a.safe,fun w k => ?_⟩
  obtain ⟨_,_,x⟩ := a.trace w k
  obtain ⟨_,_,y⟩ := b.trace w k
  exact ⟨_,_,x.seq y⟩

theorem Linked.recorded (s : Session) (q : Query) : Linked s {s with recorded := some q} :=
  ⟨fun h => ⟨h.1,fun r => Session.record_covered (h.2 r) q⟩,
    fun w k => ⟨0,0,.recorded s q w k⟩⟩

theorem Linked.run {work reply} (ok : s.run work = .ok (t,reply)) : Linked s t := by
  refine ⟨fun h => ?_,Trace.of_run ok⟩
  cases why : s.reason with
  | some _ =>
    simp only [Session.run,why,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,_⟩ := ok
    exact h
  | none =>
    have c := (Session.run_covered (h.2 why) ok).1
    exact ⟨c.store,fun _ => c⟩

theorem Linked.resume (fresh : t.saved = []) (ok : s.resume t = .ok u) : Linked s u := by
  refine ⟨fun h => ?_,fun w k => ⟨0,0,.of_resume ok w k⟩⟩
  have rel := ok
  unfold Session.resume at rel
  split at rel
  · cases rel
    exact ⟨h.1,fun ready => (Session.append_covered h.1 ready fresh ok).1⟩
  · contradiction

def Next (s : Session) (m : Memory) : Prop := ∃ t, m = some t ∧ Linked s t

private theorem kept (s : Session) : Next s (some s) := ⟨s,rfl,.refl s⟩

private theorem committed (s : Session) (run : Except String (Session × Json))
    (works : ∀ t r, run = .ok (t,r) → Linked s t) :
    Next s (commit (some s) run).1 := by
  cases run with
  | error _ => exact kept s
  | ok pair =>
    obtain ⟨t,r⟩ := pair
    exact ⟨t,rfl,works t r rfl⟩

private theorem bind_ok {α β} {m : Except String α} {f : α → Except String β} {x}
    (ok : (m >>= f) = .ok x) : ∃ a, m = .ok a ∧ f a = .ok x := by
  cases m with
  | error _ => cases ok
  | ok a => exact ⟨a,rfl,ok⟩

private theorem old_base {j} (ok : versioned (some s) j = .ok t) : t = s := by
  unfold versioned at ok
  obtain ⟨v,_,ok⟩ := bind_ok ok
  split at ok <;> cases ok
  rfl

private theorem grant_empty {j} (fresh : s.saved = []) (ok : installGrant j s = .ok t) :
    t.saved = [] := by
  unfold installGrant at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  split at ok <;> cases ok
  exact fresh

private theorem ite_ok {α} {p : Prop} [Decidable p] {a b : Except String α} {x}
    (ok : (if p then a else b) = .ok x) :
    (p ∧ a = .ok x) ∨ (¬p ∧ b = .ok x) := by
  split at ok
  · exact .inl ⟨by assumption,ok⟩
  · exact .inr ⟨by assumption,ok⟩

private theorem branch_ok {α β} {p : Prop} [Decidable p]
    {a b : Except String α} {f : α → Except String β} {x}
    (ok : (if p then a >>= f else b >>= f) = .ok x) : ∃ v, f v = .ok x := by
  split at ok <;> obtain ⟨v,_,res⟩ := bind_ok ok <;> exact ⟨v,res⟩

private theorem some_old {j : Json} {old : Option Session}
    (ok : some <$> versioned (some s) j = .ok old) : old = some s := by
  cases h : versioned (some s) j with
  | error _ => rw [h] at ok; cases ok
  | ok t =>
    rw [h] at ok
    cases ok
    rw [old_base h]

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

/-- 非重开请求的成功返回，要么沿用原会话，要么按真实提交关系向前推进。 -/
theorem handle_linked {j : Json} {ans : Reply}
    (cont : j.getObjValAs? String "op" ≠ .ok "open")
    (ok : handle (some s) j = .ok ans) : Next s ans.1 := by
  unfold handle at ok
  obtain ⟨op,eq,ok₁⟩ := bind_ok ok
  obtain ⟨work,_,ok₂⟩ := bind_ok ok₁
  clear ok ok₁
  have notOpen : (op == "open") = false := by
    apply beq_eq_false_iff_ne.mpr
    intro h
    exact cont (h ▸ eq)
  rcases ite_ok ok₂ with ⟨_,workOK⟩ | ⟨_,bad⟩
  case inr.intro => cases bad
  clear ok₂
  rcases ite_ok workOK with ⟨_,more⟩ | ⟨_,append⟩
  · obtain ⟨_,_,h⟩ := bind_ok more
    obtain ⟨t,ver,res⟩ := bind_ok h
    obtain rfl := old_base ver
    cases res
    exact committed _ _ fun _ _ ok => .run ok
  clear workOK
  rcases ite_ok append with ⟨allowed,check⟩ | ⟨_,bad⟩
  case inr.intro => cases bad
  rw [notOpen,Bool.false_or] at allowed
  obtain ⟨_,_,step⟩ := bind_ok check
  obtain ⟨_,_,fields⟩ := bind_ok step
  obtain ⟨mode,m⟩ := branch_ok fields
  rcases ite_ok m with ⟨_,good⟩ | ⟨_,bad⟩
  case inr.intro => cases bad
  rcases ite_ok good with ⟨_,base⟩ | ⟨no,_⟩
  case inr.intro => exact False.elim (no allowed)
  obtain ⟨old,ver,query⟩ := bind_ok base
  clear append check step fields m good base
  obtain rfl := some_old ver
  obtain ⟨_,_,audience⟩ := bind_ok query
  have intakeOK := audience_ok audience
  obtain ⟨_,_,after⟩ := bind_ok intakeOK
  obtain ⟨parsed,_,finish⟩ := bind_ok after
  clear query audience intakeOK after
  cases parsed
  case outside => cases finish; exact kept _
  all_goals
    rcases ite_ok finish with ⟨_,ext⟩ | ⟨_,bad⟩
    case inr.intro => cases bad
    rcases ite_ok ext with ⟨_,record⟩ | ⟨_,process⟩
    · cases record
      exact ⟨_,rfl,.recorded ..⟩
    clear finish ext
    dsimp only at process
    rcases ite_ok process with ⟨_,temp⟩ | ⟨_,publish⟩
    · cases temp
      exact kept _
    cases publish
    apply committed
    intro t reply run
    obtain ⟨initial,started,post⟩ := bind_ok run
    have fresh : initial.saved = [] := by
      first
      | exact (Session.start_covered started).2.2.2.1
      | cases started; rfl
    obtain ⟨grant,granted,rest⟩ := bind_ok post
    obtain ⟨current,resumed,done⟩ := bind_ok rest
    exact (Linked.resume (grant_empty fresh granted) resumed).trans (.run done)

/-- 解析失败也在范围内。只有明确的 open 请求可能开始新的记账周期。 -/
def Continuing (line : String) : Prop :=
  (Json.parse line >>= fun j => j.getObjValAs? String "op") ≠ .ok "open"

theorem request_linked (s : Session) {line : String} (cont : Continuing line) :
    Next s (request (some s) line).1 := by
  unfold request
  cases ok : Json.parse line >>= handle (some s) with
  | error _ => exact kept s
  | ok ans =>
    obtain ⟨j,parsed,res⟩ := bind_ok ok
    apply handle_linked _ res
    intro bad
    apply cont
    rw [parsed]
    exact bad

theorem request_trace (s : Session) {line : String} (cont : Continuing line) :
    ∃ t, (request (some s) line).1 = some t ∧
      (s.Covered → t.reason = none → t.Covered) ∧
      ∀ w k, ∃ r e, Trace s t w k r e := by
  obtain ⟨t,mem,rel⟩ := request_linked s cont
  exact ⟨t,mem,fun cov => (rel.safe ⟨cov.store,fun _ => cov⟩).2,rel.trace⟩

/-- 与 serve 一样，每次只把 request 返回的第一个分量交给下一行。
    任意有限串允许夹杂拒绝、临查、记录、冲突和连续追加。 -/
theorem requests_linked (s : Session) (lines : List String)
    (cont : ∀ line ∈ lines, Continuing line) :
    Next s (lines.foldl (fun m line => (request m line).1) (some s)) := by
  induction lines generalizing s with
  | nil => exact kept s
  | cons line lines ih =>
    obtain ⟨t,mem,a⟩ := request_linked s (cont line (by simp))
    obtain ⟨u,tail,b⟩ := ih t (fun l h => cont l (by simp [h]))
    rw [List.foldl_cons,mem]
    exact ⟨u,tail,a.trans b⟩

theorem requests_once (s : Session) (lines : List String)
    (cont : ∀ line ∈ lines, Continuing line) :
    ∃ t, lines.foldl (fun m line => (request m line).1) (some s) = some t ∧
      (Safe s → Safe t) ∧
      ∀ w k, ∃ r e, Trace s t w k r e ∧
        r ≤ (if (Init.lookup w s.table.entries).isSome then 0 else 1) ∧
        e ≤ (if (StepReuse.lookup s.table.trial k).isSome then 0 else 1) ∧
        s.turn ≤ t.turn := by
  obtain ⟨t,mem,rel⟩ := requests_linked s lines cont
  refine ⟨t,mem,rel.safe,fun w k => ?_⟩
  obtain ⟨r,e,path⟩ := rel.trace w k
  exact ⟨r,e,path,path.once⟩

#print axioms handle_linked
#print axioms request_linked
#print axioms request_trace
#print axioms requests_linked
#print axioms requests_once

end Joint.FrontierEntry
