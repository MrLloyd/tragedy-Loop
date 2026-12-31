import Protagonist.IntervalComplete

/-! 同票区间证书只比较授权列，完整保留快照、组和控制。 -/
namespace Joint.Interval
open Rule Machine Control Rule.Space

structure Same (h : Target) (p q : Cut) : Prop where
  snap : p.snap = q.snap
  pc : p.pc = q.pc
  groups : p.groups = q.groups
  column : ∀ v ∈ h, p.column v.seat = q.column v.seat

def equalAt (h : Target) (p q : Cut) :=
  p.pc == q.pc && p.groups == q.groups && p.snap.now == q.snap.now &&
    (h.all fun v => p.column v.seat == q.column v.seat) && p.snap == q.snap

variable {h : Target} {p q : Cut}

theorem equalAt_same (e : equalAt h p q = true) : Same h p q := by
  simp only [equalAt,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at e
  exact ⟨e.2,e.1.1.1.1,e.1.1.1.2,e.1.2⟩

theorem Same.fit (e : Same h p q) :
    compatible h p = compatible h q ∧ stop h p = stop h q := by
  have same (x : Joint.View × Nat) (m : x ∈ h.zipIdx) :
      p.column x.1.seat = q.column x.1.seat :=
    e.column _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp m))
  unfold compatible stop
  rw [e.groups]
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp only [List.all_eq_true] <;>
    apply forall_congr' <;> rintro ⟨v,k⟩ <;> apply forall_congr' <;> intro m <;> rw [same (v,k) m]

theorem Same.rest (e : Same h p q) : remainder h p = remainder h q := by
  unfold remainder
  rw [e.groups]
  congr 1
  apply List.map_congr_left
  intro v m
  rw [e.column _ m]

theorem Same.advance (e : Same h p q) (ms r next) :
    Same h (push h p ms r next) (push h q ms r next) := by
  refine ⟨?_,rfl,?_,?_⟩
  · simp [push,e.snap]
  · simp [push,e.groups]
  · intro v m
    simp [push,e.column _ m]

theorem Same.next (e : Same h p q) (a vs) {f : Cut → Bool}
    (recall : ∀ {p q}, Same h p q → f p = f q) :
    extend h p a f vs = extend h q a f vs := by
  have changeEq : ∀ env, changes p a env = changes q a env := by
    intro env
    simp [changes,e.snap]
  have postEq : matchesPost h p a vs = matchesPost h q a vs := by
    have obs : observed p a vs = observed q a vs := by
      simp [observed,changeEq]
    simp only [matchesPost,obs,e.snap,e.pc]
    split
    · rfl
    · exact (e.advance ..).fit.1
  have bridge {p q : Cut} (m : Same h p q) {u} (r : link h p a vs = .ok u) :
      ∃ v, link h q a vs = .ok v ∧ Same h u v := by
    have eq (env) : changes p a env = changes q a env := by simp [changes,m.snap]
    simp only [link,eq,m.snap,SlotBridge.bindOK] at r ⊢
    obtain ⟨env,b,⟨raw,z⟩,c,cs,d,⟨guard,out⟩,i,pc,v,w,r,ms,msEq,j⟩ := r
    cases j
    exact ⟨_,⟨env,b,(_,z),c,cs,d,(guard,out),i,pc,v,w,r,ms,msEq,rfl⟩,m.advance ..⟩
  unfold extend
  rw [postEq]
  cases hp : link h p a vs with
  | ok u =>
    obtain ⟨v,r,eq⟩ := bridge e hp
    rw [r]
    exact recall eq
  | error msg =>
    cases hq : link h q a vs with
    | error => rfl
    | ok v =>
      obtain ⟨u,r,_⟩ := bridge ⟨e.snap.symm,e.pc.symm,e.groups.symm,fun a m => (e.column a m).symm⟩ hq
      rw [hp] at r
      contradiction

theorem Same.back_eq (e : Same h p q) (k : Nat) : back h k p = back h k q := by
  induction k generalizing p q with
  | zero => simp only [back,e.fit.1,e.fit.2,ended,e.pc]
  | succ k ih =>
    have demandEq (f tail) : demand p f tail = demand q f tail := by
      simp [demand,e.snap]
    simp only [back,e.fit.1,e.fit.2,e.pc,demandEq]
    repeat' first | rfl | apply e.next _ _ (fun a => ih a) | split
    apply Bool.eq_iff_iff.mpr
    simp only [anyChoice,ordered_iff,e.rest]
    apply exists_congr
    intro vs
    simp only [e.next _ _ (fun a => ih a)]
    simp [agrees,original,e.snap]

def Strong (h : Target) (p : Cut) := ∀ k, back h k p = true

structure Stamp (h : Target) where
  point : Cut
  proof : Strong h point

abbrev Index (h : Target) := List (Stamp h)

def lookup (h : Target) (saved : Index h) (q : Cut) :=
  let size := q.snap.past.length
  saved.any fun x => size == x.point.snap.past.length && equalAt h x.point q

theorem hit {saved} (ok : lookup h saved q = true) : Strong h q := by
  obtain ⟨x,_,hold⟩ := List.any_eq_true.mp ok
  intro k
  rw [← (equalAt_same (Bool.and_eq_true_iff.mp hold).2).back_eq k]
  exact x.proof k

end Joint.Interval
