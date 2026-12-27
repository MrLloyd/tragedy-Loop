import Rules.FriendlyReviewTotal

namespace Rule.Friendly.Evidence
open Retry Lifetime Space Safety Casting Machine Round
set_option maxRecDepth 7000
set_option maxHeartbeats 750000

def Sample.key (a : Sample) (x : Pair) := a.owner.pair x.2
def Sample.capacity (a : Sample) :=
  match a.rows with
  | [] => 0
  | x :: _ => room (a.readings x).c

def Sample.rank (a : Sample) (left : Nat) : Budget :=
  (left,a.capacity,(a.rows.filter a.allowed).length)

theorem Real.commonSlot {s a} (real : Real s a)
    {x y} (hx : x ∈ a.rows) (hy : y ∈ a.rows) :
    (a.readings x).c.wm = (a.readings y).c.wm ∧
    (a.readings x).c.now.ex = (a.readings y).c.now.ex := by
  have wx := (real.observations x hx).wm []
  have wy := (real.observations y hy).wm []
  have ex := (real.observations x hx).slot []
  have ey := (real.observations y hy).slot []
  simp only [moduleIs,Stock.meter,f,E.eq,E.key,Casting.get,E.n,eval.eq_1,eval.eq_3,
    eval.eq_5] at wx wy ex ey
  exact ⟨V.b.inj (Except.ok.inj (wx.symm.trans wy)),V.n.inj (Except.ok.inj (ex.symm.trans ey))⟩

theorem Real.capacity {s a} (real : Real s a) {x} (hx : x ∈ a.rows) :
    a.capacity = room (a.readings x).c := by
  unfold Sample.capacity
  cases eq : a.rows with
  | nil => rw [eq] at hx; cases hx
  | cons y ys =>
    obtain ⟨wm,ex⟩ := real.commonSlot (x := y) (by rw [eq]; exact List.mem_cons_self ..) hx
    simp only [room,wm,ex]

/-- 逐项实质条件可不同。拒绝只给本次完整声明加记录，不能消去其它目标的记录。 -/
structure Registered (old fresh : Reading) (key : V) : Prop where
  sameContext : fresh.c = afterRefusal old.c
  updated : ∃ pre post, Neutral old.c pre ∧ Neutral (afterRefusal old.c) post ∧
    fresh.h = old.h ++ pre ++ [⟨(afterRefusal old.c).now,some key⟩] ++ post
  on : (fresh.c.wm → 30 ≤ fresh.c.now.ex) → fresh.gate = true

theorem Registered.afterScan {old fresh k} (entry : Registered old fresh k)
    (stable : old.c.wm → 30 ≤ old.c.now.ex) (q : V) :
    scan fresh.c (some q) fresh.h = (scan old.c (some q) old.h || q == k) := by
  obtain ⟨pre,post,p,r,h⟩ := entry.updated
  rw [entry.sameContext,h,neutral_append _ _ _ _ r,scan_snoc,scan_after _ stable,
    neutral_append _ _ _ _ p]
  simp [update,same_point]

theorem Registered.higher {old fresh k} (entry : Registered old fresh k)
    (stable : old.c.wm → 30 ≤ old.c.now.ex) :
    fresh.c.wm → 30 ≤ fresh.c.now.ex := by
  rw [entry.sameContext,afterRefusal]
  split
  · intro h
    exact Nat.le_succ_of_le (stable h)
  · exact stable

theorem Registered.less {old fresh k} (entry : Registered old fresh k)
    (stable : old.c.wm → 30 ≤ old.c.now.ex) {x : Pair} {o}
    (ok : selected o fresh x) :
    selected o old x ∧ o.pair x.2 ≠ k := by
  have high := entry.higher stable
  rw [selected,entry.on high] at ok
  change keep fresh.c fresh.h (ask (o.pair x.2)) = true at ok
  have absent : scan fresh.c (some (o.pair x.2)) fresh.h = false := by
    cases e : scan fresh.c (some (o.pair x.2)) fresh.h
    · rfl
    · rw [no_retry _ _ _ high e] at ok
      cases ok
  rw [entry.afterScan stable] at absent
  simp at absent
  simp [selected,Retry.keep,ask,absent]

structure Denial (a b : Sample) (x : Pair) : Prop where
  before : ∃ s, Real s a
  after : ∃ t, Real t b
  chosen : x ∈ a.rows
  selectable : a.allowed x
  owner : b.owner = a.owner
  sameRows : b.rows = a.rows
  recorded : ∀ y ∈ a.rows, Registered (a.readings y) (b.readings y) (a.key x)

theorem Denial.contract {a b x} (deny : Denial a b x)
    (stable : (a.readings x).c.wm → 30 ≤ (a.readings x).c.now.ex) :
    (b.rows.filter b.allowed).length < (a.rows.filter a.allowed).length := by
  obtain ⟨s,real⟩ := deny.before
  have shrink : ∀ y ∈ a.rows, b.allowed y → a.allowed y ∧ a.key y ≠ a.key x := by
    intro y m ok
    obtain ⟨wm,ex⟩ := real.commonSlot m deny.chosen
    rw [Sample.allowed,deny.owner] at ok
    exact (deny.recorded y m).less (by rw [wm,ex]; exact stable) ok
  have reduced : b.rows.filter b.allowed = (a.rows.filter a.allowed).filter b.allowed := by
    rw [deny.sameRows,List.filter_filter]
    apply List.filter_congr
    intro q m
    cases eq : b.allowed q
    · simp
    · simp [(shrink q m eq).1]
  rw [reduced]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨x,List.mem_filter.mpr ⟨deny.chosen,deny.selectable⟩,fun ok =>
    (shrink x deny.chosen ok).2 rfl⟩

theorem Denial.decrease {a b x} (deny : Denial a b x) (left : Nat) :
    Earlier (b.rank left) (a.rank left) := by
  obtain ⟨_,r⟩ := deny.before
  obtain ⟨_,t⟩ := deny.after
  have before := r.capacity deny.chosen
  have after := t.capacity (x := x) (by rw [deny.sameRows]; exact deny.chosen)
  have next := (deny.recorded x deny.chosen).sameContext
  unfold Sample.rank
  apply Prod.Lex.right
  rw [before,after,next]
  by_cases high : (a.readings x).c.wm → 30 ≤ (a.readings x).c.now.ex
  · have roomEq : room (afterRefusal (a.readings x).c) = room (a.readings x).c := by
      cases wm : (a.readings x).c.wm
      · simp [room,afterRefusal,wm]
      · have := high wm
        simp [room,afterRefusal,wm]
        omega
    rw [roomEq]
    exact Prod.Lex.right _ (deny.contract high)
  · apply Prod.Lex.left
    change room (afterRefusal (a.readings x).c) < room (a.readings x).c
    cases wm : (a.readings x).c.wm <;> simp [wm,room,afterRefusal] at high ⊢ <;> omega

inductive Revisit : Sample × Nat → Sample × Nat → Prop
  | finish {a b i j} : j < i → Revisit (a,i) (b,j)
  | deny {a b i x} : Denial a b x → Revisit (a,i) (b,i)

theorem Revisit.decreases {x y} (visit : Revisit x y) :
    Earlier (y.1.rank y.2) (x.1.rank x.2) := by
  cases visit with
  | finish h => exact Prod.Lex.left _ _ h
  | deny refused => exact refused.decrease _

theorem revisits_finite (visits : Nat → Sample × Nat)
    (actual : ∀ i, Revisit (visits i) (visits (i+1))) : False :=
  no_chain (fun i => (visits i).1.rank (visits i).2) (fun i => (actual i).decreases)

end Rule.Friendly.Evidence
