import Protagonist.Protocol

/-! 以真实未中票计数，每个固定身份只允许首次访问消费一次。
    跨版本提交保存表，清空旧票，计数在提交前分批求和。 -/
namespace Joint.FrontierTrace
open Rule Machine StepReuse StepReuse.Traversal

variable {o : Owner} {b : Bool} {p : Scope o b}

/-- 正规化与执行沿用 StepReuse.request 在缺项时签发的实际 miss 位。 -/
def paid (t : Trial p) (k : Key) :=
  (t.newest.filter fun e => decide (e.1 = k) && e.2.miss).length

def credit (t : Trial p) (k : Key) : Nat :=
  if (lookup t k).isSome then 0 else 1

private theorem charge (t : Trial p) (a : StepReuse.Address) (j k : Key) :
    let r := StepReuse.request t a j
    let n := if j = k ∧ r.1.miss then 1 else 0
    paid r.2 k = paid t k + n ∧ credit t k = n + credit r.2 k := by
  dsimp only [credit]
  rw [afterScope]
  by_cases e : j = k
  · subst j
    cases h : lookup t k <;> simp [StepReuse.request,h,paid]
  · cases h : lookup t j <;> simp [StepReuse.request,h,e,paid]

/-- 将页内 Calls 拼在任意后缀之前，计数来自首尾实际票列之差。 -/
private theorem calls_prefix {t u : Trial p} (h : Calls t u) (k : Key)
    {q : Scope o b} {v : Trial q} {m} (tail : Chain k u m v) :
    ∃ n, Chain k t (n+m) v ∧ paid u k = paid t k + n ∧ credit t k = n + credit u k := by
  induction h generalizing m with
  | nil => exact ⟨0,by simpa,by simp,by simp⟩
  | one t a j => exact ⟨_,.call t a j tail,charge t a j k⟩
  | seq _ _ left right =>
    obtain ⟨nr,cr,pr,br⟩ := right tail
    obtain ⟨nl,cl,pl,bl⟩ := left cr
    exact ⟨nl+nr,by rw [Nat.add_assoc]; exact cl,by omega,by omega⟩

theorem counted {t u : Trial p} (h : Calls t u) (k : Key) :
    let n := paid u k - paid t k
    Chain k t n u ∧ n ≤ credit t k ∧ paid t k ≤ paid u k ∧ credit t k = n + credit u k := by
  obtain ⟨n,chain,spent,bal⟩ := calls_prefix h k (.stop _)
  have bound := onceScope t k chain
  dsimp only
  rw [show paid u k - paid t k = n by omega]
  exact ⟨chain,bound,by omega,bal⟩

def spare {q : Query} (es : List (Init.Entry q)) (w : String) : Nat :=
  if (Init.lookup w es).isSome then 0 else 1

/-- 只计该原串第一次进入 Init.compute 的机会，包含解析拒绝等负结果。 -/
def fetching {q : Query} (es : List (Init.Entry q)) (v w : String) :=
  if v = w then spare es w else 0

private theorem fetch_balance {q : Query} (es : List (Init.Entry q)) (v w : String) :
    spare es w = fetching es v w + spare (Init.fetch v es).2 w := by
  by_cases e : v = w
  · subst v
    have got := Init.retained w w es (.inl rfl)
    simp [fetching,spare,got]
  · unfold Init.fetch
    cases h : Init.lookup v es <;> simp [fetching,e,spare,Init.lookup]

private theorem transfer_credit {o' b'} (t : Trial p) (q : Scope o' b') (e : o = o') (k : Key) :
    credit ({base := e ▸ StepReuse.commit t} : Trial q) k = credit t k := by
  subst o'
  simp [credit,lookup,committedScope]

def leftRoot (s : Session) (w : String) := spare s.table.entries w
def leftStep (s : Session) (k : Key) := credit s.table.trial k
def spent (s : Session) (k : Key) := paid s.table.trial k

structure Balance (s t : Session) (w : String) (k : Key) (r e : Nat) : Prop where
  roots : leftRoot s w = r + leftRoot t w
  steps : leftStep s k = e + leftStep t k
  clock : s.turn ≤ t.turn

theorem Balance.trans {s t u w k r e r' e'} (a : Balance s t w k r e)
    (b : Balance t u w k r' e') : Balance s u w k (r+r') (e+e') :=
  ⟨by rw [a.roots,b.roots,Nat.add_assoc],by rw [a.steps,b.steps,Nat.add_assoc],
    Nat.le_trans a.clock b.clock⟩

theorem resumed {s next t : Session} (ok : s.resume next = .ok t) (w : String) (k : Key) :
    Balance s t w k 0 0 ∧ t.turn = s.turn ∧ spent t k = 0 := by
  unfold Session.resume at ok
  split at ok
  · rename_i ext
    cases ok
    refine ⟨⟨?_,?_,Nat.le_refl _⟩,rfl,rfl⟩
    · simp only [leftRoot,spare,Session.inheritFrom,Init.carried,Nat.zero_add]
    · rw [Nat.zero_add]
      exact (transfer_credit s.table.trial _ (Session.owner_eq ext) k).symm
  · contradiction

private def Page (s t : Session) (w : String) (k : Key) (r : Nat) : Prop :=
    Balance s t w k r (spent t k - spent s k) ∧ spent s k ≤ spent t k ∧
    t.turn = (if s.prior.isEmpty then s.turn+1 else s.turn) ∧ t.prior = s.prior.drop 1

private theorem accepted {s : Session} {tab : s.plan.Table s.version} {w k r}
    (xs : List Hit) (root : leftRoot s w = r + spare tab.entries w)
    (step : credit s.table.trial k = (paid tab.trial k - paid s.table.trial k) + credit tab.trial k)
    (incr : paid s.table.trial k ≤ paid tab.trial k) :
    Page s (s.accept xs tab) w k r := by
  refine ⟨⟨root,step,?_⟩,incr,rfl,rfl⟩
  simp only [Session.accept]
  split <;> omega

private theorem visited {s t : Session} {a : Session.Ticket} (ok : s.visit a = .ok t)
    (w : String) (k : Key) : Page s t w k (fetching s.table.entries a.w w) := by
  have root := fetch_balance s.table.entries a.w w
  unfold Session.visit at ok
  dsimp only at ok
  split at ok
  · cases ok
    exact accepted _ root (by simp) (Nat.le_refl _)
  · cases ok
    exact accepted _ root (by simp) (Nat.le_refl _)
  · contradiction
  · rename_i j initial _
    split at ok
    · contradiction
    · cases ok
      let deck := Session.startDeck s.table.decks a.w initial
      have h := (Frontier.runPump a.w a.address a.fast s.plan.q.target s.table.trial
        deck a.depth).property.2
      obtain ⟨_,_,inc,balance⟩ := counted h k
      exact accepted _ root balance inc

def rootCall (s : Session) (w : String) :=
  match s.pick with
  | some a => fetching s.table.entries a.w w
  | none => 0

private theorem one_page {s t : Session} (ok : s.one = .ok t) (w : String) (k : Key) :
    Page s t w k (rootCall s w) := by
  unfold Session.one at ok
  unfold rootCall
  cases e : s.pick with
  | some a =>
    rw [e] at ok
    exact visited ok w k
  | none =>
    rw [e] at ok
    cases ok
    exact accepted _ (by simp [leftRoot]) (by simp) (Nat.le_refl _)

/-- 只在证明中数成功路径上 Init.fetch 的未中次数。 -/
def rootCalls (s : Session) (w : String) : Nat → Nat
  | 0 => 0
  | n+1 => rootCall s w + match s.one with
    | .ok u => rootCalls u w n
    | .error _ => 0

theorem advanced {s t : Session} {n} (ok : s.advance n = .ok t) (w : String) (k : Key) :
    Balance s t w k (rootCalls s w n) (spent t k - spent s k) ∧
    spent s k ≤ spent t k ∧ t.turn + s.prior.length = s.turn + n + t.prior.length := by
  induction n generalizing s with
  | zero =>
    cases ok
    exact ⟨⟨by simp [rootCalls],by simp,Nat.le_refl _⟩,Nat.le_refl _,rfl⟩
  | succ n ih =>
    rw [Session.advance] at ok
    cases first : s.one with
    | error _ => simp [first,Except.bind] at ok
    | ok u =>
      simp only [first,Except.bind] at ok
      obtain ⟨a,pa,turn,next⟩ := one_page first w k
      obtain ⟨b,pb,clock⟩ := ih ok
      have plus : spent t k - spent s k = spent u k - spent s k + (spent t k - spent u k) := by
        omega
      rw [plus,rootCalls,first]
      refine ⟨a.trans b,Nat.le_trans pa pb,?_⟩
      rw [turn,next] at clock
      cases p : s.prior <;> simp [p] at clock ⊢ <;> omega

/-- 只串接成功提交的同会话工作。重开新局、临查副本和失败回滚须分开统计。
    版本切换前先结清当前票序列，携带执行结果并清空旧票。 -/
inductive Trace : Session → Session → String → Key → Nat → Nat → Prop where
  | refl (s w k) : Trace s s w k 0 0
  | recorded (s q w k) : Trace s {s with recorded := some q} w k 0 0
  | of_resume {s next t : Session} (ok : s.resume next = .ok t) (w k) : Trace s t w k 0 0
  | batch {s t : Session} {n} (ok : s.advance n = .ok t) (w k) :
      Trace s t w k (rootCalls s w n) (spent t k - spent s k)
  | seq {s t u w k r e r' e'} :
      Trace s t w k r e → Trace t u w k r' e' → Trace s u w k (r+r') (e+e')

namespace Trace

theorem of_run {s t : Session} {work : Nat} {reply : Lean.Json}
    (ok : s.run work = .ok (t,reply)) (w : String) (k : Key) :
    ∃ r e, Trace s t w k r e := by
  cases reason : s.reason with
  | some _ =>
    simp only [Session.run,reason,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,_⟩ := ok
    exact ⟨0,0,.refl ..⟩
  | none =>
    cases run : s.advance work with
    | error _ => simp [Session.run,reason,run,Bind.bind,Except.bind,pure,Except.pure] at ok
    | ok u =>
      simp only [Session.run,reason,run,Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq,
        Prod.mk.injEq] at ok
      obtain ⟨rfl,_⟩ := ok
      exact ⟨_,_,.batch run w k⟩

variable {s t : Session} {w : String} {k : Key} {r e : Nat}

theorem balance (h : Trace s t w k r e) : Balance s t w k r e := by
  induction h with
  | refl => exact ⟨by simp,by simp,Nat.le_refl _⟩
  | recorded => exact ⟨by rw [Nat.zero_add]; rfl,by rw [Nat.zero_add]; rfl,Nat.le_refl _⟩
  | of_resume ok w k => exact (resumed ok w k).1
  | batch ok w k => exact (advanced ok w k).1
  | seq _ _ left right => exact left.trans right

/-- 对任何已提交工作后缀，已算身份实际未中次数为零，其余至多一次。
    k 可取任意正规化键或带原始标签的执行键。 -/
theorem once (h : Trace s t w k r e) :
    r ≤ (if (Init.lookup w s.table.entries).isSome then 0 else 1) ∧
    e ≤ (if (lookup s.table.trial k).isSome then 0 else 1) ∧ s.turn ≤ t.turn := by
  obtain ⟨roots,steps,clock⟩ := h.balance
  change r ≤ leftRoot s w ∧ e ≤ leftStep s k ∧ _
  rw [roots,steps]
  exact ⟨Nat.le_add_right ..,Nat.le_add_right ..,clock⟩

theorem no_replay (h : Trace s t w k r e)
    (rootDone : (Init.lookup w s.table.entries).isSome = true)
    (stepDone : (lookup s.table.trial k).isSome = true) :
    r = 0 ∧ e = 0 ∧ s.turn ≤ t.turn := by
  simpa [rootDone,stepDone] using h.once

end Trace

end Joint.FrontierTrace
