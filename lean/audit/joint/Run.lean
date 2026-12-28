import Protagonist.Equivalence
namespace Joint
open Lean

def credit (s : Session) (o : Option Hit) : Session :=
  match o with
  | none => s
  | some h =>
    let k := gameKey h.candidate
    if !s.keys.contains k then
      {s with saved := h::s.saved, keys := k::s.keys}
    else s

theorem credit_keys (s : Session) (o : Option Hit) (k : String) :
    k ∈ (credit s o).keys ↔ k ∈ s.keys ∨ ∃ h ∈ o, gameKey h.candidate = k := by
  cases o with
  | none => simp [credit]
  | some h =>
    dsimp [credit]
    split
    · simp [or_comm,eq_comm]
    · rename_i hmem
      simp at hmem
      simp
      exact fun e => e ▸ hmem

theorem run_one (s t : Session) (o : Option Hit) (ready : s.reason = none)
    (h : s.one = .ok (t,o)) : ∃ reply, s.run 1 = .ok (credit t o,reply) := by
  simp only [Session.run,ready]
  cases o with
  | none => simp [h, credit, Bind.bind,Except.bind,pure,Except.pure,Except.map] <;> exact ⟨_,rfl⟩
  | some x =>
    by_cases k : gameKey x.candidate ∈ t.keys <;>
      simp [h,k,credit,Bind.bind,Except.bind,pure,Except.pure,Except.map] <;> exact ⟨_,rfl⟩
structure Clocked (p : Plan) (n : Nat) (s : Session) : Prop where
  plan : s.plan = p
  ready : s.reason = none
  empty : s.prior = []
  init : s.initial = p.family 0
  turn : s.turn = n
  address : s.address = diagonal (n/2)

theorem clock_credit {p n s} (a : Clocked p n s) (o) : Clocked p n (credit s o) := by
  cases o with
  | none => exact a
  | some h =>
    dsimp [credit]
    split
    · exact ⟨a.plan,a.ready,a.empty,a.init,a.turn,a.address⟩
    · exact a

theorem stable {s t : Session} {o} (no : s.prior = [])
    (h : s.one = .ok (t,o)) : t.keys = s.keys ∧ t.reason = s.reason := by
  simp [Session.one,no,Bind.bind,Except.bind,pure,Except.pure] at h
  split at h <;> simp_all
  rcases h with ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem advance {s : Session} {p n} (rules : Interpretation p) (a : Clocked p n s) :
    ∃ t reply o, s.run 1 = .ok (t,reply) ∧ Clocked p (n+1) t ∧
      (∀ k, k ∈ t.keys ↔ k ∈ s.keys ∨ ∃ hit ∈ o, gameKey hit.candidate = k) ∧
      (∀ hit ∈ o, Original p.q (gameKey hit.candidate)) ∧
      (∀ i : Nat, n = 2*i+1 →
        checkPage p.q (p.family (diagonal i).cap) (diagonal i) = .ok o) := by
  obtain ⟨u,o,one,pl,turn,empty,init,addr,ok⟩ :=
    visit s (by rw [a.plan]; exact rules) a.empty (by rw [a.plan];exact a.init)
  obtain ⟨keys,reason⟩ := stable a.empty one
  obtain ⟨reply,step⟩ := run_one s u o a.ready one
  refine ⟨credit u o,reply,o,step,clock_credit ?_ o,?_,?_,?_⟩
  · refine ⟨pl.trans a.plan,reason.trans a.ready,empty,init.trans a.init,by rw [turn,a.turn],?_⟩
    rw [addr,a.turn,a.address]
    split
    · rename_i he
      have := beq_iff_eq.mp he
      rw [show (n+1)/2 = n/2 by omega]
    · rename_i he
      simp at he
      rw [show (n+1)/2 = n/2+1 by omega,diagonal]
  · intro k
    rw [credit_keys,keys]
  · intro hit mem
    rw [← a.plan]
    exact (ok hit mem).2
  · intro i hi
    have fixed : scan s i = s := by
      have ad : s.address = diagonal i := by rw [a.address,show n/2 = i by omega]
      simp only [scan,← a.plan ▸ a.init,← a.empty,← hi,← a.turn,← ad]
    rw [← a.plan,← scan_result s i,fixed,one]
    rfl

inductive Ticks (s : Session) : Nat → Session → Prop where
  | start : Ticks s 0 s
  | step {n t u reply} : Ticks s n t → t.run 1 = .ok (u,reply) → Ticks s (n+1) u

theorem ticks_sound {p s n t} (rules : Interpretation p) (base : Clocked p 0 s)
    (before : ∀ k ∈ s.keys, Original p.q k) (walks : Ticks s n t) :
    Clocked p n t ∧ ∀ k ∈ t.keys, Original p.q k := by
  induction walks with
  | start => exact ⟨base,before⟩
  | step _ run ih =>
    obtain ⟨u,r,o,result,clock,keys,ok,_⟩ := advance rules ih.1
    rw [result] at run
    cases run
    refine ⟨clock,?_⟩
    intro k hk
    rcases (keys k).mp hk with old | ⟨h,mem,rfl⟩
    · exact ih.2 k old
    · exact ok h mem

theorem ticks_exist {p s} (rules : Interpretation p) (start : Clocked p 0 s) (n : Nat) :
    ∃ t, Ticks s n t ∧ Clocked p n t := by
  induction n with
  | zero => exact ⟨s,.start,start⟩
  | succ i ih =>
    obtain ⟨t,prev,clock⟩ := ih
    obtain ⟨u,_,_,run,c,_⟩ := advance rules clock
    exact ⟨u,.step prev run,c⟩

/-- 固定版本，无旧项待延伸时，持续调用真正的 Session.run 1 的已发键总并集。 -/
theorem run_union_iff (p : Plan) (s : Session) (rules : Interpretation p)
    (start : Clocked p 0 s) (old : ∀ k ∈ s.keys, Original p.q k) (k : String) :
    (∃ n t, Ticks s n t ∧ k ∈ t.keys) ↔ Original p.q k := by
  constructor
  · rintro ⟨n,t,path,mem⟩
    exact (ticks_sound rules start old path).2 _ mem
  · intro member
    obtain ⟨i,h,page,key⟩ := (union_iff p rules k).mpr member
    obtain ⟨t,path,clock⟩ := ticks_exist rules start (2*i+1)
    obtain ⟨u,_,o,run,_,keys,_,atPage⟩ := advance rules clock
    have eq := atPage i rfl
    rw [page] at eq
    cases eq
    exact ⟨_,u,.step path run,(keys k).mpr (.inr ⟨h,rfl,key⟩)⟩

#print axioms run_one
#print axioms advance
#print axioms ticks_sound
#print axioms ticks_exist
#print axioms run_union_iff

end Joint
