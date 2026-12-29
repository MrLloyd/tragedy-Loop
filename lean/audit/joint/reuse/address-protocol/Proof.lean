import audit.joint.reuse.«address-eq».Proof
import Protagonist.Protocol

namespace Joint.StepReuse.Traversal.ProtocolAudit
open Lean Compare
set_option maxHeartbeats 1500000

inductive Related : Memory → Memory → Prop
  | empty : Related none none
  | pair (s : Session) (l r : Pool s) (h : Same l r) :
      Related (some (vary s l)) (some (vary s r))

-- 记录实际提交的变化。整段包含依赖类型的键和票，方向为最新在前。
inductive Change : Memory → Memory → Memory → Memory → Prop
  | keep (m n) : Change m n m n
  | reset (m n) (s : Session) : Change m n (some s) (some s)
  | record (s : Session) (l r : Pool s) (q : Query) (h : Same l r) :
      Change (some (vary s l)) (some (vary s r))
        (some {vary s l with recorded := some q}) (some {vary s r with recorded := some q})
  | batch (s : Session) (l r : Pool s) (c : Cut s) (x y : Pool s)
      (h : Same x y) (tickets : ∃ a, x.newest = a ++ l.newest ∧ y.newest = a ++ r.newest) :
      Change (some (vary s l)) (some (vary s r)) (some (atCut s c x)) (some (atCut s c y))

variable {m n a b : Memory}

theorem preserved (h : Related m n) (e : Change m n a b) : Related a b := by
  cases e with
  | keep => exact h
  | reset _ _ s => exact .pair s s.table.trial s.table.trial (fun _ => rfl)
  | record s l r q eq => exact .pair {s with recorded := some q} l r eq
  | batch s l r c x y eq _ => exact .pair (atCut s c x) x y eq

def Both (m n : Memory) (u v : Reply) := u.2 = v.2 ∧ Change m n u.1 v.1

def Sync (m n : Memory) : Except String Reply → Except String Reply → Prop
  | .error e, .error f => e = f
  | .ok u, .ok v => Both m n u v
  | _, _ => False

theorem versions (h : Related m n) : m.map (·.version) = n.map (·.version) := by
  cases h <;> rfl

theorem rejected (h : Related m n) (status why : String) :
    Both m n (reject m status why) (reject n status why) := by
  cases h <;> exact ⟨rfl,.keep ..⟩

theorem moreEq (s : Session) (l r : Pool s) (h : Same l r) (w : Nat) :
    Both (some (vary s l)) (some (vary s r))
      (Joint.commit (some (vary s l)) ((vary s l).run w))
      (Joint.commit (some (vary s r)) ((vary s r).run w)) := by
  rcases runEq s l r w with ⟨e,u,v⟩ | ⟨j,c,x,y,u,v,g⟩
  · rw [u,v]
    exact ⟨rfl,.keep ..⟩
  rw [u,v]
  obtain ⟨eq,t⟩ := exactSpan g h
  exact ⟨rfl,.batch s l r c x y eq t⟩

theorem viaBind {α : Type} (x : Except String α) (f g : α → Except String Reply)
    (k : ∀ i, Sync m n (f i) (g i)) : Sync m n (x >>= f) (x >>= g) := by
  cases x with
  | error => exact Eq.refl _
  | ok i => exact k i

theorem viaIf (p : Prop) [Decidable p] (u v x y : Except String Reply)
    (yes : Sync m n u x) (no : Sync m n v y) :
    Sync m n (if p then u else v) (if p then x else y) := by split <;> assumption

theorem viaPure {α : Type} (x : α) (f g : α → Except String Reply)
    (k : Sync m n (f x) (g x)) : Sync m n (pure x >>= f) (pure x >>= g) := k

theorem viaThrow {α : Type} (e : String) (f g : α → Except String Reply) :
    Sync m n (throw e >>= f) (throw e >>= g) := Eq.refl e

theorem viaVersion (h : Related m n) (j : Json) (f g : Session → Except String Reply)
    (k : ∀ (s : Session) (l r : Pool s), Same l r →
      m = some (vary s l) → n = some (vary s r) → Sync m n (f (vary s l)) (g (vary s r))) :
    Sync m n (versioned m j >>= f) (versioned n j >>= g) := by
  cases h with
  | empty => exact Eq.refl _
  | pair s l r e =>
    simp only [versioned, Bind.bind, Except.bind]
    cases j.getObjValAs? Nat "version" with
    | error => exact Eq.refl _
    | ok v =>
      by_cases eq : (v == s.version) = true <;>
        simp only [vary, eq, if_true, if_false]
      · exact k s l r e rfl rfl
      · exact Eq.refl _

theorem viaBase (h : Related m n) (j : Json) (f g : Memory → Except String Reply)
    (k : ∀ (s : Session) (l r : Pool s), Same l r →
      m = some (vary s l) → n = some (vary s r) →
      Sync m n (f (some (vary s l))) (g (some (vary s r)))) :
    Sync m n ((some <$> versioned m j) >>= f) ((some <$> versioned n j) >>= g) := by
  have aux (x : Except String Session) (a : Memory → Except String Reply) :
      ((some <$> x) >>= a) = (x >>= fun t => a (some t)) := by cases x <;> rfl
  rw [aux,aux]
  exact viaVersion h j _ _ k

theorem finish (h : Related m n) (res : Except String (Session × Json)) :
    Both m n (Joint.commit m res) (Joint.commit n res) := by
  cases res with
  | error => exact rejected h _ _
  | ok p => exact ⟨rfl,.reset m n p.1⟩

theorem boundary (h : Related m n) (res : Except String (Session × Json)) (tag : String) :
    Sync m n (pure ((Joint.commit m res).1,(Joint.commit m res).2.setObjVal! "boundary" (.str tag)))
      (pure ((Joint.commit n res).1,(Joint.commit n res).2.setObjVal! "boundary" (.str tag))) :=
  And.intro (congrArg (fun j : Json => j.setObjVal! "boundary" (.str tag)) (finish h res).1)
    (finish h res).2

theorem viaIntake (j : Json) (f g : Intake → Except String Reply)
    (k : ∀ i, Sync m n (f i) (g i)) : Sync m n (intake j >>= f) (intake j >>= g) :=
  viaBind _ f g k

theorem handleEq (h : Related m n) (j : Json) : Sync m n (handle m j) (handle n j) := by
  dsimp only [handle]
  apply viaBind; intro op
  apply viaBind; intro work
  apply viaIf
  case no => apply viaThrow
  apply viaPure
  apply viaIf
  case yes =>
    apply viaBind; intro
    apply viaVersion h
    intro s l r e a b
    subst m; subst n
    exact moreEq s l r e work
  apply viaPure
  apply viaIf
  case no => apply viaThrow
  apply viaPure
  apply viaBind; intro
  apply viaIf
  all_goals first | apply viaPure | (apply viaBind; intro mode)
  all_goals apply viaIf
  all_goals first | apply viaThrow | apply viaPure
  all_goals apply viaIf
  all_goals first | apply viaPure | (apply viaBase h; intro s l r e a b)
  all_goals apply viaBind; intro aud
  all_goals apply viaIf
  all_goals first | apply viaPure | (apply viaBind; intro vs; apply viaIf)
  all_goals first | apply viaThrow | apply viaPure | skip
  all_goals apply viaIntake; intro parsed; cases parsed <;> simp only
  all_goals first | apply viaIf | exact rejected h _ _ | skip
  all_goals first | apply viaThrow | apply viaPure | skip
  all_goals try apply viaIf
  all_goals try apply viaPure
  all_goals try apply viaIf
  all_goals try apply viaPure
  all_goals first
    | (rw [versions h, (finish h _).1]; exact And.intro rfl (.keep m n))
    | (rw [versions h]; apply boundary h)
    | (subst m; subst n; exact And.intro rfl (.record s l r _ e))

theorem requestEq (h : Related m n) (line : String) :
    Both m n (Joint.request m line) (Joint.request n line) := by
  unfold Joint.request
  simp only [Bind.bind, Except.bind]
  cases Json.parse line with
  | error => exact rejected h _ _
  | ok j =>
    simp only
    have e := handleEq h j
    cases u : handle m j <;> cases v : handle n j <;> rw [u,v] at e
    · exact rejected h _ _
    · exact False.elim e
    · exact False.elim e
    · exact e

-- 只描述每一步真实调用的性质，不实现另一份分派器。
def Trace (m n : Memory) : List String → Prop
  | [] => Related m n
  | line :: rest =>
    let u := Joint.request m line
    let v := Joint.request n line
    Both m n u v ∧ u.2.compress = v.2.compress ∧ Related u.1 v.1 ∧ Trace u.1 v.1 rest

theorem finite (h : Related m n) (lines : List String) : Trace m n lines := by
  induction lines generalizing m n with
  | nil => exact h
  | cons line rest ih =>
    have e := requestEq h line
    have next := preserved h e.2
    exact ⟨e,congrArg Json.compress e.1,next,ih next⟩


-- 单列成功条件，排除把空段和回滚混为一谈。
theorem success (s : Session) (l r : Pool s) (h : Same l r) (w : Nat)
    (t : Session) (j : Json) (ok : (vary s l).run w = .ok (t,j)) :
    ∃ (c : Cut s) (x y : Pool s), t = atCut s c x ∧
      (vary s r).run w = .ok (atCut s c y,j) ∧ Same x y ∧
      ∃ a, x.newest = a ++ l.newest ∧ y.newest = a ++ r.newest := by
  rcases runEq s l r w with ⟨_,u,_⟩ | ⟨_,c,x,y,u,v,g⟩
  · rw [ok] at u; contradiction
  rw [ok] at u
  obtain ⟨ht,hj⟩ := Prod.mk.inj (Except.ok.inj u)
  exact ⟨c,x,y,ht,by rw [hj]; exact v,exactSpan g h⟩
#check preserved
#print axioms preserved
#check versions
#print axioms versions
#check rejected
#print axioms rejected
#check moreEq
#print axioms moreEq
#check viaBind
#print axioms viaBind
#check viaIf
#print axioms viaIf
#check viaPure
#print axioms viaPure
#check viaThrow
#print axioms viaThrow
#check viaVersion
#print axioms viaVersion
#check viaBase
#print axioms viaBase
#check finish
#print axioms finish
#check boundary
#print axioms boundary
#check viaIntake
#print axioms viaIntake
#check handleEq
#print axioms handleEq
#check requestEq
#print axioms requestEq
#check finite
#print axioms finite
#check success
#print axioms success
-- 同一次冷请求的增量表与合并重开表可区分 discard。
theorem discardDiff {o : Owner} {b : Bool} (p : Scope o b) (a : Address) (k : Key) :
    ∃ x y : Trial p, Same x y ∧ (discard x).get? k ≠ (discard y).get? k := by
  let t : Trial p := {base := {}}
  let x := (StepReuse.request t a k).2
  refine ⟨x,resume x p,fun j => (resumedScope x j p).symm,?_⟩
  change (discard x).get? k ≠ (StepReuse.commit x).get? k
  rw [committedScope]
  have warm := afterScope t a k k
  rw [dif_pos rfl] at warm
  have cold : lookup t k = none := by simp [lookup,t]
  unfold x
  rw [warm]
  simp [discard,StepReuse.request,cold,t,lookup]

theorem replacement (m n : Memory) (s : Session) (j : Json) :
    Joint.commit m (.ok (s,j)) = (some s,j) ∧ Joint.commit n (.ok (s,j)) = (some s,j) :=
  ⟨rfl,rfl⟩

#check discardDiff
#print axioms discardDiff
#check replacement
#print axioms replacement
end Joint.StepReuse.Traversal.ProtocolAudit

