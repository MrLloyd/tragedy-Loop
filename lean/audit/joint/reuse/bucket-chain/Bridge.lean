-- 由 check.py 接在完整 GrantCheck 后，同一模块使用其私有 post 组合引理。
namespace Audit.Grant
open Joint Lean

def Good (s : Session) := s.Covered ∨ (s.reason.isSome = true ∧ s.saved = [])
def GoodMemory (m : Memory) := ∀ s, m = some s → Good s

variable {m : Memory} {s : Session} {j : Json}

theorem goodSome (h : Good s) : GoodMemory (some s) := by
  intro t e
  cases e
  exact h

theorem goodVersion (old : GoodMemory m) (ok : versioned m j = .ok s) : Good s := by
  cases m with
  | none => contradiction
  | some u =>
    apply old
    simp only [versioned,Bind.bind,Except.bind] at ok
    cases hj : j.getObjValAs? Nat "version" with
    | error => simp [hj] at ok
    | ok n =>
      rw [hj] at ok
      (repeat' split at ok) <;> cases ok <;> rfl

theorem goodRun (h : Good s) (n : Nat) : post (s.run n) (fun r => Good r.1) := by
  rintro ⟨t,r⟩ ok
  rcases h with cov | ⟨bad,empty⟩
  · exact Or.inl (Session.run_covered cov ok).1
  · cases e : s.reason with
    | none => simp [e] at bad
    | some why =>
      simp only [Session.run,e,Bind.bind,Except.bind,pure,Except.pure,
        Except.ok.injEq,Prod.mk.injEq] at ok
      rw [← ok.1]
      exact Or.inr ⟨bad,empty⟩

theorem goodCommit {res : Except String (Session × Json)} (old : GoodMemory m)
    (hr : post res (fun x => Good x.1)) : GoodMemory (commit m res).1 := by
  cases res with
  | error => exact old
  | ok p => exact goodSome (hr _ rfl)

theorem goodOpen (q : Query) (v n : Nat) (xs : List Hit)
    (anchors : ∀ x ∈ xs, Anchored q x) :
    post ((Session.start q v xs).bind fun t => (installGrant j t).bind (·.run n))
      (fun r => Good r.1) := by
  apply bindOk
  intro t ht
  have cov := (Session.start_covered anchors ht).1
  apply bindOk
  intro u hu
  apply goodRun
  left
  have keep : post (installGrant j t) Session.Covered := by
    dsimp only [installGrant]
    apply bindOk
    intro a _
    apply bindOk
    intro b _
    split
    · apply pureOk
      exact ⟨cov.ready,cov.sound,cov.prior,cov.past⟩
    · intro x hx; contradiction
  exact keep u hu

theorem anchorsOf (base : Session) (hb : Good base) (q : Query)
    (ext : q.extendsOld base.plan.q = true) : ∀ x ∈ base.saved, Anchored q x := by
  rcases hb with cov | blocked
  · exact fun x hx => transfer ext (cov.sound x hx).anchor
  · simp [blocked.2]

theorem goodBase {f : Memory → Except String Reply} {p : Reply → Prop}
    (old : GoodMemory m) (k : ∀ t, Good t → post (f (some t)) p) :
    post ((some <$> versioned m j) >>= f) p := by
  cases ok : versioned m j with
  | error => intro _ he; contradiction
  | ok t => exact k t (goodVersion old ok)

set_option maxHeartbeats 1800000 in
theorem goodHandle (old : GoodMemory m) (j : Json) :
    post (handle m j) (fun r => GoodMemory r.1) := by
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
    exact goodCommit old (goodRun (goodVersion old ht) work)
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
    case' h => intro; refine goodBase (j := j) old ?_; intro base hb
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
    intro parsed _
    cases parsed <;> simp only
    case outside => apply pureOk; exact old
  all_goals
    try
      apply ifOk
      case g => intro; exact failBind
      intro he
      have ext := (Bool.and_eq_true _ _).mp he |>.1
      apply pureBind
      apply ifOk
      case h =>
        intro
        apply pureOk
        apply goodSome
        rcases hb with cov | bad
        · exact Or.inl (Session.record_covered cov _)
        · exact Or.inr bad
      intro
  all_goals
    apply pureBind
    apply ifOk
    case h => intro; apply pureOk; exact old
    intro
    apply pureBind
    apply pureOk
    refine goodCommit old ?_
    first
    | exact goodRun (Or.inr ⟨rfl,rfl⟩) _
    | exact goodOpen _ _ _ _ (anchorsOf base hb _ ext)
    | exact goodOpen _ _ _ [] (by simp)

theorem goodPrefix {h : List String} (p : Prefix h m) : GoodMemory m := by
  induction p with
  | initial => intro s e; contradiction
  | @next past old prev l ih =>
    unfold request
    cases hp : Json.parse l with
    | error => exact ih
    | ok j =>
      simp only [Bind.bind,Except.bind]
      cases hr : handle old j with
      | error => exact ih
      | ok r => exact goodHandle ih j _ hr

theorem activeCovered {h : List String} (p : Prefix h (some s))
    (active : s.reason = none) : s.Covered := by
  rcases goodPrefix p s rfl with cov | bad
  · exact cov
  · simp [active] at bad

theorem actualHistory {h : List String} (p : Prefix h (some s))
    (active : s.reason = none) (w : String) (r : List Rule.Machine.Label) :
    (∃ n t reply, s.run n = .ok (t,reply) ∧ ∃ x ∈ t.saved, x.writing = w ∧ x.path = r) ↔
    OriginalHistory s.plan.q w r :=
  per_history (activeCovered p active) w r

end Audit.Grant

namespace Audit.Grant
open Joint
-- 在实际可达断面上给正额度下界，避免只靠 n=0 命中。
theorem actualEventual {h : List String} {s : Session} (p : Prefix h (some s))
    (active : s.reason = none) {x : Hit} (valid : ValidHit s.plan.q x) :
    ∃ bound, 0 < bound ∧ ∀ n ≥ bound, ∃ t reply, s.run n = .ok (t,reply) ∧ x ∈ t.saved :=
  Session.eventual_hit (activeCovered p active) valid

-- 接口反例。Calls 接受同地址两次，故仅有 Calls 不蕴涵地址唯一。
theorem repeatAddress {o : StepReuse.Owner} {p : StepReuse.Plan o}
    (t : StepReuse.Trial p) (a : StepReuse.Address) (k : StepReuse.Key) :
    let u := (StepReuse.request t a k).2
    let v := (StepReuse.request u a k).2
    StepReuse.Traversal.Calls t v ∧
      v.newest.map (fun x => x.2.address) = a :: a :: t.newest.map (fun x => x.2.address) := by
  dsimp only
  refine ⟨.seq (.one t a k) (.one _ a k), ?_⟩
  rw [(StepReuse.trace _ _ _).2.1, List.map_cons, (StepReuse.trace _ _ _).1,
      (StepReuse.trace t a k).2.1, List.map_cons, (StepReuse.trace t a k).1]
end Audit.Grant

namespace Audit.Grant
open Joint Audit.SessionCheck

theorem ticketSuffix {o : StepReuse.Owner} {b : Bool} {p : StepReuse.Scope o b}
    {t u : StepReuse.Trial p} (calls : StepReuse.Traversal.Calls t u) :
    ∃ added, u.newest = added ++ t.newest := by
  induction calls with
  | nil => exact ⟨[],rfl⟩
  | one t a k =>
    refine ⟨[⟨k,(StepReuse.request t a k).1⟩],?_⟩
    unfold StepReuse.request
    split <;> rfl
  | seq _ _ left right =>
    obtain ⟨xs,hx⟩ := left
    obtain ⟨ys,hy⟩ := right
    exact ⟨ys ++ xs, by rw [hy,hx,List.append_assoc]⟩

theorem batchTickets {s t : Session} (runs : Batches s t) :
    ∃ u : StepReuse.Trial (s.plan.scope s.version s.table.grant),
      snap t = ⟨s.plan,s.version,s.table.grant,u⟩ ∧
      ∃ added, u.newest = added ++ s.table.trial.newest := by
  have h := (batches_link runs).1
  generalize snap t = y at *
  cases h with
  | mk calls => exact ⟨_,rfl,ticketSuffix calls⟩
end Audit.Grant
