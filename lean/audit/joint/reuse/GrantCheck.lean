import Protagonist.Protocol

/-! 从 serve 的空记忆起，证明每个可续算计划的授权都来自之前确实受理过的输入。
    这里只核请求的许可位和席序，不证明客户端身份。 -/
namespace Audit.Grant
open Joint Lean

variable {α β : Type}

private def post (r : Except String α) (p : α → Prop) : Prop :=
  ∀ y, r = .ok y → p y

private theorem bindOk {r : Except String α} {f : α → Except String β} {p : β → Prop}
    (h : ∀ a, r = .ok a → post (f a) p) : post (r >>= f) p := by
  cases r with
  | error e => intro y hy; contradiction
  | ok a => exact h _ rfl

private theorem ifOk {c : Prop} [Decidable c] {x y : Except String α} {p : α → Prop}
    (h : c → post x p) (g : ¬ c → post y p) : post (if c then x else y) p := by
  split <;> first | apply h; assumption | apply g; assumption

private theorem pureOk {v : α} {p : α → Prop} (h : p v) : post (pure v) p := by
  intro y hy
  cases hy
  exact h

private theorem pureBind {v : α} {f : α → Except String β} {p : β → Prop}
    (h : post (f v) p) : post (pure v >>= f) p := h

private theorem failBind {x : String} {f : α → Except String β} {p : β → Prop} :
    post (throw x >>= f) p := by
  intro y hy
  contradiction


def Provenance (history : List String) (s : Session) : Prop :=
  s.reason.isSome ∨ ∃ line ∈ history, ∃ j : Json, ∃ g : s.plan.Grant,
    Json.parse line = .ok j ∧ intake j = .ok (.accepted s.plan.q) ∧
    s.table.grant = some g ∧ Joint.permission j = .ok g.val

def Safe (history : List String) : Memory → Prop
  | none => True
  | some s => Provenance history s

variable {h : List String} {m : Memory} {j : Json} {s : Session} {l : String}

theorem extend (old : Safe h m) (l : String) : Safe (l :: h) m := by
  cases m with
  | none => exact True.intro
  | some s =>
    rcases old with blocked | ⟨line,mem,a,g,rest⟩
    · exact Or.inl blocked
    · exact Or.inr ⟨line,List.mem_cons_of_mem _ mem,a,g,rest⟩

theorem kept (old : Safe h m) (ok : versioned m j = .ok s) : Provenance h s := by
  cases m with
  | none => contradiction
  | some u =>
    have e : s = u := by
      simp only [versioned,Bind.bind,Except.bind] at ok
      cases hj : j.getObjValAs? Nat "version" with
      | error => simp [hj] at ok
      | ok n =>
        rw [hj] at ok
        (repeat' split at ok) <;> cases ok <;> rfl
    subst s
    exact old

theorem grant_kept (s : Session) : s.workItem.2.grant = s.table.grant := by
  simp only [Session.workItem]
  (repeat' split) <;> rfl

theorem one (hs : Provenance h s) : post s.one (Provenance h) := by
  rw [Session.one_eq]
  cases s.batch with
  | error => intro t ht; contradiction
  | ok hits =>
    intro t ht
    cases ht
    rcases hs with bad | ⟨line,mem,a,g,parse,ok,grant,p⟩
    · exact Or.inl bad
    · exact Or.inr ⟨line,mem,a,g,parse,ok,(grant_kept s).trans grant,p⟩

theorem advance (hs : Provenance h s) (n : Nat) : post (s.advance n) (Provenance h) := by
  induction n generalizing s with
  | zero => intro _ e; cases e; exact hs
  | succ n ih =>
    rw [Session.advance]
    apply bindOk
    intro t ht
    exact ih (one hs _ ht)

theorem run (hs : Provenance h s) (n : Nat) :
    post (s.run n) (fun r => Provenance h r.1) := by
  dsimp only [Session.run]
  cases s.reason with
  | some => exact pureOk hs
  | none =>
    apply pureBind
    apply bindOk
    intro t ht
    exact pureOk (advance hs n t ht)

theorem installed (hp : Json.parse l = .ok j) (hq : intake j = .ok (.accepted s.plan.q)) :
    post (installGrant j s) (Provenance (l::h)) := by
  dsimp only [installGrant]
  apply bindOk
  intro a _
  apply bindOk
  intro b p
  split
  · apply pureOk
    exact Or.inr ⟨l, List.mem_cons_self, j, _, hp, hq, rfl, p⟩
  · intro t ht; contradiction

theorem started {q v xs t} (ok : Session.start q v xs = .ok t) : t.plan.q = q := by
  cases a : prepare q.rankedSeed <;> simp [Session.start,makePlan,a,Bind.bind,Except.bind,
    pure,Except.pure] at ok
  cases ok
  rfl

theorem opened {q : Query} (hp : Json.parse l = .ok j) (hq : intake j = .ok (.accepted q))
    (v n : Nat) (xs : List Hit) :
    post ((Session.start q v xs).bind fun t => (installGrant j t).bind (·.run n))
      (fun r => Provenance (l::h) r.1) := by
  apply bindOk
  intro t ht
  apply bindOk
  intro u hu
  exact run (installed hp (by rw [started ht]; exact hq) _ hu) _

theorem committed {res : Except String (Session × Json)} (old : Safe h m)
    (hr : post res (fun x => Provenance h x.1)) :
    Safe h (commit m res).1 := by
  cases res with
  | error => exact old
  | ok p => exact hr _ rfl

theorem fromVersion {f : Memory → Except String Reply} {p : Reply → Prop}
    (old : Safe h m) (k : ∀ t, Provenance h t → post (f (some t)) p) :
    post ((some <$> versioned m j) >>= f) p := by
  cases ok : versioned m j with
  | error => intro _ he; contradiction
  | ok t => exact k t (kept old ok)

set_option maxHeartbeats 900000 in
theorem handle_safe (old : Safe h m) (hp : Json.parse l = .ok j) :
    post (handle m j) (fun r => Safe (l::h) r.1) := by
  have prior := extend old l
  dsimp only [handle]
  apply bindOk
  intro op _
  apply bindOk
  intro work _
  apply ifOk
  case g => intro; exact failBind
  intro
  apply pureBind
  apply ifOk
  case h =>
    intro
    apply bindOk
    intro _ _
    apply bindOk
    intro t ht
    apply pureOk
    exact committed prior (run (kept prior ht) work)
  intro
  apply ifOk
  case g => intro; exact failBind
  intro
  apply pureBind
  apply bindOk
  intro _ _
  apply ifOk
  case' h => intro; apply bindOk; intro mode _
  case' g => intro; apply pureBind
  all_goals
    apply ifOk
    case g => intro; exact failBind
    intro
    apply pureBind
    apply ifOk
    case' h => intro; refine fromVersion (j := j) prior ?_; intro base hb
    case' g => intro; apply pureBind
  all_goals
    apply bindOk
    intro a _
    apply ifOk
    case' h =>
      intro
      apply bindOk
      intro vs _
      apply ifOk
      case g => intro; exact failBind
      intro
      apply pureBind
    case' g => intro; apply pureBind
  all_goals
    apply bindOk
    intro parsed hi
    cases parsed <;> simp only
    case outside => apply pureOk; exact prior
  all_goals
    try
      apply ifOk
      case g => intro; exact failBind
      intro
      apply pureBind
      apply ifOk
      case h => intro; apply pureOk; exact hb
      intro
  all_goals
    apply pureBind
    apply ifOk
    case h => intro; apply pureOk; exact prior
    intro
    apply pureBind
    apply pureOk
    refine committed prior ?_
    first | exact opened hp hi _ _ _ | exact run (Or.inl rfl) _

theorem request_safe (old : Safe h m) (l : String) :
    Safe (l::h) (request m l).1 := by
  unfold request
  cases hp : Json.parse l with
  | error => exact extend old _
  | ok j =>
    simp only [Bind.bind,Except.bind]
    cases hr : handle m j with
    | error => exact extend old _
    | ok r => exact handle_safe old hp _ hr

/-- 只用于证明。历史按最新请求在前记录，覆盖任一有限前缀。 -/
inductive Prefix : List String → Memory → Prop where
  | initial : Prefix [] none
  | next {past old} (p : Prefix past old) (input : String) :
      Prefix (input :: past) (request old input).1

theorem every_prefix (p : Prefix h m) : Safe h m := by
  induction p with
  | initial => exact True.intro
  | next _ l ih => exact request_safe ih l

theorem runnable (p : Prefix h (some s)) (active : s.reason = none) :
    ∃ line ∈ h, ∃ j : Json, ∃ g : s.plan.Grant, Json.parse line = .ok j ∧
      intake j = .ok (.accepted s.plan.q) ∧ s.table.grant = some g ∧
      Joint.permission j = .ok g.val := by
  rcases every_prefix p with bad | grant
  · simp [active] at bad
  · exact grant

theorem joint (p : Prefix h (some s)) (active : s.reason = none)
    (joint : s.plan.q.audience = "joint") :
    ∃ line ∈ h, ∃ j : Json, Json.parse line = .ok j ∧
      intake j = .ok (.accepted s.plan.q) ∧ j.getObjValAs? Bool "authorized" = .ok true ∧
      s.plan.q.target.map View.seat = ["0","1","2"] := by
  obtain ⟨line,mem,j,⟨allow,proof⟩,parsed,ok,_,perm⟩ := runnable p active
  refine ⟨line,mem,j,parsed,ok,?_⟩
  rw [joint] at proof
  cases allow with
  | false =>
    change Except.error "需指定主人公单席或明示联合授权" = _ at proof
    contradiction
  | true =>
    change Except.ok ["0","1","2"] = _ at proof
    change Joint.permission j = .ok true at perm
    unfold Joint.permission at perm
    split at perm
    · exact ⟨perm,(Except.ok.inj proof).symm⟩
    · change Except.ok false = _ at perm
      cases perm

#print axioms grant_kept
#print axioms installed
#print axioms handle_safe
#print axioms request_safe
#print axioms every_prefix
#print axioms runnable
#print axioms joint
end Audit.Grant
