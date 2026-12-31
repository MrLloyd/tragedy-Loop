import Protagonist.Protocol

/-! 实际恢复顺序、原位解释与计费。下列定理直接量化通过 Session.one、
    advance 和 resume 得到的状态，不要求原计划与新计划的同号候选相等。 -/
namespace Joint.Session
open Lean

/-- 仅在证明里将分开的两段队列投成一条有序列，保留所有原位置。 -/
def pending (s : Session) : List (String ⊕ Recheck) :=
  s.prior.map Sum.inl ++ s.recovery.map Sum.inr

theorem pending_length (s : Session) : s.pending.length = s.backlog := by
  simp [pending,backlog]

theorem pending_head (s : Session) (i : Nat) (p : Recheck)
    (h : s.recovery[i]? = some p) :
    s.pending[s.prior.length + i]? = some (.inr p) := by
  simp only [pending]
  rw [List.getElem?_append_right (by simp),List.length_map,Nat.add_sub_cancel_left,
    List.getElem?_map,h]
  rfl

theorem outstanding_perm (s : Session) :
    s.outstanding.Perm (s.table.deferred.reverse.map Deferred.page ++ s.recovery) :=
  List.mergeSort_perm ..

theorem outstanding_sorted (s : Session) :
    s.outstanding.Pairwise fun a b =>
      a.origin.version < b.origin.version ∨
      (a.origin.version = b.origin.version ∧ a.turn ≤ b.turn) := by
  let ord := fun a b : Recheck =>
    if a.origin.version == b.origin.version then decide (a.turn ≤ b.turn)
    else decide (a.origin.version < b.origin.version)
  have eq (a b : Recheck) : ord a b = true ↔
      a.origin.version < b.origin.version ∨
      (a.origin.version = b.origin.version ∧ a.turn ≤ b.turn) := by
    simp only [ord,beq_iff_eq]
    split <;> simp only [decide_eq_true_eq] <;> omega
  have trans : ∀ a b c, ord a b = true → ord b c = true → ord a c = true := by
    intro a b c
    simp only [eq]
    omega
  have total : ∀ a b, (ord a b || ord b a) = true := by
    intro a b
    simp only [Bool.or_eq_true,eq]
    omega
  exact (List.sorted_mergeSort trans total _).imp fun {a b} h => (eq a b).mp h

theorem outstanding_iff (s : Session) (p : Recheck) :
    p ∈ s.outstanding ↔ (∃ d ∈ s.table.deferred, d.page = p) ∨ p ∈ s.recovery := by
  rw [s.outstanding_perm.mem_iff]
  simp

theorem recover_perm (s t : Session) :
    (s.recoverOrder t).Perm (s.table.deferred.reverse.map Deferred.page ++ s.recovery ++
      (List.range s.turn).map (Recheck.mk t.origin)) :=
  s.outstanding_perm.append_right _

theorem recover_new (s t : Session) {i : Nat} (h : i < s.turn) :
    (s.recoverOrder t)[s.outstanding.length+i]? = some ⟨t.origin,i⟩ := by
  simp only [recoverOrder]
  rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
    List.getElem?_map,List.getElem?_range h]
  rfl

theorem resume_recovery {s t u : Session} (h : s.resume t = .ok u) :
    u.turn = s.turn ∧ u.table.consumed = 0 ∧ u.table.deferred = [] ∧
    u.prior = s.resumeOrder ∧ u.recovery = s.recoverOrder t ∧
    u.origin = t.origin ∧ u.table.decks = s.table.decks := by
  unfold resume at h
  split at h
  · cases h
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · contradiction

theorem resume_old {s t u : Session} (h : s.resume t = .ok u) {p : Recheck}
    (old : (∃ d ∈ s.table.deferred, d.page = p) ∨ p ∈ s.recovery) :
    p ∈ u.recovery := by
  rw [(resume_recovery h).2.2.2.2.1]
  exact List.mem_append_left _ ((s.outstanding_iff p).mpr old)

theorem resume_budget {s t u : Session} (h : s.resume t = .ok u) :
    u.backlog = s.resumeOrder.length +
      (s.table.deferred.length + s.recovery.length + s.turn) := by
  obtain ⟨_,_,_,priority,rows,_⟩ := resume_recovery h
  rw [backlog,priority,rows,(s.recover_perm t).length_eq]
  simp [Nat.add_assoc]

/-- 一次扣账只移动一个位置，无票的空洞与条件性暂缓也移动一次。 -/
structure Paid (s t : Session) (n : Nat) : Prop where
  origin : t.origin = s.origin
  pending : t.pending = s.pending.drop n
  consumed : t.table.consumed = s.table.consumed + min n s.backlog
  turn : t.turn = s.turn + (n - s.backlog)

theorem Paid.left {s t : Session} {n} (h : Paid s t n) :
    t.backlog = s.backlog - n := by
  rw [← pending_length,h.pending,List.length_drop,pending_length]

theorem Paid.add {s t u : Session} {m n} (h : Paid s t m) (g : Paid t u n) :
    Paid s u (m+n) := by
  refine ⟨g.origin.trans h.origin,?_,?_,?_⟩
  · rw [g.pending,h.pending,List.drop_drop]
  · rw [g.consumed,h.consumed,h.left]
    omega
  · rw [g.turn,h.turn,h.left]
    omega

theorem accept_paid (s : Session) (xs : List Hit) (tab : s.plan.Table s.version) :
    Paid s (s.accept xs tab) 1 := by
  refine ⟨rfl,?_,?_,?_⟩ <;>
    cases p : s.prior <;> cases q : s.recovery <;>
    simp [pending,backlog,accept,ordinary,p,q] <;> omega

theorem visit_paid {s t : Session} {k} (ok : s.visit k = .ok t) : Paid s t 1 := by
  unfold visit at ok
  rcases rootChoice_spec s k with ⟨_,e,_⟩ | e
  · rw [e] at ok; cases ok; apply accept_paid
  simp only [e] at ok
  split at ok
  · cases ok; apply accept_paid
  · cases ok; apply accept_paid
  · contradiction
  · split at ok
    · contradiction
    · cases ok; apply accept_paid

theorem one_paid {s t : Session} (ok : s.one = .ok t) : Paid s t 1 := by
  unfold one at ok
  split at ok
  · exact visit_paid ok
  · cases ok; apply accept_paid
  · cases ok; apply accept_paid

theorem advance_paid {s t : Session} {n} (ok : s.advance n = .ok t) : Paid s t n := by
  induction n generalizing s with
  | zero =>
    cases ok
    exact ⟨rfl,rfl,by simp,by simp⟩
  | succ n ih =>
    rw [advance] at ok
    cases step : s.one with
    | error => simp [step,Except.bind] at ok
    | ok u =>
      simp only [step,Except.bind] at ok
      exact Nat.add_comm 1 n ▸ (one_paid step).add (ih ok)

theorem run_paid {s t : Session} {n reply} (ready : s.reason = none)
    (ok : s.run n = .ok (t,reply)) : Paid s t n := by
  cases step : s.advance n with
  | error => simp [run,ready,step,Bind.bind,Except.bind,pure,Except.pure] at ok
  | ok u =>
    simp only [run,ready,step,Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq,
      Prod.mk.injEq] at ok
    exact ok.1 ▸ advance_paid step

theorem pick_recheck {s : Session} {p : Recheck} (h : s.pending[0]? = some (.inr p)) :
    s.pick = pickSlot s.plan.q p (recheckAddress p s.table.consumed) := by
  cases a : s.prior with
  | cons => simp [pending,a] at h
  | nil =>
    cases b : s.recovery with
    | nil => simp [pending,a,b] at h
    | cons page tail =>
      simp [pending,a,b] at h
      cases h
      simp [pick,a,b]

theorem Paid.prior_at {s u : Session} {n w} (h : Paid s u n)
    (pos : s.prior[n]? = some w) :
    u.pick = .ticket ⟨w,true,s.plan.q.budget 0,⟨.prior,s.table.consumed+n,[]⟩⟩ := by
  have lt : n < s.prior.length := (List.getElem?_eq_some_iff.mp pos).choose
  have head : u.pending[0]? = some (.inl w) := by
    rw [h.pending,List.getElem?_drop,Nat.add_zero,Session.pending,List.getElem?_append_left
      (by simpa using lt),List.getElem?_map,pos]
    rfl
  have le : n ≤ s.backlog := by unfold backlog; omega
  have plan : u.plan = s.plan := congrArg Origin.plan h.origin
  cases a : u.prior with
  | nil => cases b : u.recovery <;> simp [Session.pending,a,b] at head
  | cons x xs =>
    simp [Session.pending,a] at head
    rw [pick,a]
    simp only [head,h.consumed,Nat.min_eq_left le,plan]

theorem Paid.recheck_at {s u : Session} {n i} {p : Recheck} (h : Paid s u n)
    (pos : s.recovery[i]? = some p) (atIndex : n = s.prior.length + i) :
    u.pick = pickSlot s.plan.q p (recheckAddress p (s.table.consumed + n)) := by
  have head : u.pending[0]? = some (.inr p) := by
    rw [h.pending,List.getElem?_drop,Nat.add_zero,atIndex]
    exact s.pending_head i p pos
  have len : i < s.recovery.length := (List.getElem?_eq_some_iff.mp pos).choose
  have le : n ≤ s.backlog := by unfold backlog; omega
  have plan : u.plan = s.plan := congrArg Origin.plan h.origin
  rw [pick_recheck head,h.consumed,Nat.min_eq_left le,plan]

/-- 新计划下标 i 重核时，用本版预算和实际的原层。即使旧位置没有 deck 也有此票位。 -/
theorem resume_new_at {s t u v : Session} {i n : Nat} (app : s.resume t = .ok u)
    (lt : i < s.turn) (advance : u.advance n = .ok v)
    (idx : n = s.resumeOrder.length + (s.outstanding.length+i)) :
    v.pick = pickSlot t.plan.q ⟨t.origin,i⟩ (recheckAddress ⟨t.origin,i⟩ n) := by
  obtain ⟨_,zero,_,priority,rows,org,_⟩ := resume_recovery app
  have atPos := s.recover_new t lt
  rw [← rows] at atPos
  rw [← priority] at idx
  have h := (advance_paid advance).recheck_at atPos idx
  have plan : u.plan = t.plan := congrArg Origin.plan org
  simpa only [zero,Nat.zero_add,plan] using h

theorem defer_saved {s : Session} {item : Deferred} (h : s.pick = .defer item) :
    ∃ t, s.one = .ok t ∧ t.table.deferred = item :: s.table.deferred ∧
      t.table.decks = s.table.decks ∧ t.saved = s.saved ∧ Paid s t 1 := by
  rw [one,h]
  exact ⟨_,rfl,rfl,rfl,rfl,accept_paid ..⟩

theorem erase_mem (k : String) (xs seen : List String) :
    k ∈ List.eraseDups.loop xs seen ↔ k ∈ xs ∨ k ∈ seen := by
  induction xs generalizing seen with
  | nil => simp [List.eraseDups.loop]
  | cons head tail ih =>
    rw [List.eraseDups.loop]
    split
    · rename_i found
      have mem := List.elem_iff.mp found
      rw [ih,List.mem_cons]
      by_cases h : k = head
      · simp [h,mem]
      · simp [h]
    · simp only [ih,List.mem_cons]
      rw [or_left_comm,or_assoc]

def roots (s : Session) := s.table.decks.map Prod.fst

theorem resumeOrder_iff (s : Session) (w : String) :
    w ∈ s.resumeOrder ↔ w ∈ s.saved.map Hit.writing ∨ w ∈ s.roots := by
  simp only [resumeOrder,List.eraseDups,erase_mem,List.not_mem_nil,or_false,List.mem_append,
    List.mem_map,roots,List.mem_partition.symm]

/-- 真实优先串均有前沿。只用 saved 和 decks 形成下一版优先段，不重复拼接旧队尾。 -/
structure Backed (s : Session) : Prop where
  hits : s.saved.map Hit.writing ⊆ s.roots
  strings : s.prior ⊆ s.roots

theorem start_backed {q v s} (ok : start q v [] = .ok s) : s.Backed := by
  cases p : prepare q.rankedSeed with
  | error _ => simp [start,makePlan,p,Bind.bind,Except.bind] at ok
  | ok plans =>
    simp only [start,makePlan,p,Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ok
    cases ok
    exact ⟨by simp,by simp⟩

theorem Backed.resume {s t u : Session} (old : s.Backed) (fresh : t.saved = [])
    (ok : s.resume t = .ok u) : u.Backed ∧ s.prior ⊆ u.prior := by
  unfold Session.resume at ok
  split at ok
  · cases ok
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp [inheritFrom,fresh]
    · intro w hw
      exact ((s.resumeOrder_iff w).mp hw).elim (fun h => old.hits h) id
    · intro w hw
      exact (s.resumeOrder_iff w).mpr (.inr (old.strings hw))
  · contradiction

theorem Backed.record {s : Session} (old : s.Backed) (q : Query) :
    Backed {s with recorded := some q} := ⟨old.hits,old.strings⟩

theorem save_roots (ds : List (String × Frontier.Deck)) (w : String) (d : Frontier.Deck) :
    ds.map Prod.fst ⊆ (saveDeck ds w d).map Prod.fst := by
  intro v mem
  rcases List.mem_map.mp mem with ⟨⟨a,b⟩,hm,rfl⟩
  by_cases eq : a = w
  · simp [saveDeck,eq]
  · exact List.mem_map.mpr ⟨(a,b),List.mem_cons_of_mem _
      (List.mem_filter.mpr ⟨hm,by simp [eq]⟩),rfl⟩

theorem Backed.accept {s : Session} {xs : List Hit} {tab : s.plan.Table s.version}
    (old : s.Backed) (remain : s.roots ⊆ tab.decks.map Prod.fst)
    (new : xs.map Hit.writing ⊆ tab.decks.map Prod.fst) :
    Backed (s.accept xs tab) := by
  constructor
  · intro w mem
    simp only [Session.accept,List.map_append,List.map_reverse,List.mem_append,List.mem_reverse] at mem
    exact mem.elim (fun h => new h) (fun h => remain (old.hits h))
  · intro w mem
    exact remain (old.strings (List.mem_of_mem_drop mem))

/-- 正常工作只增添新的暂缓项。换目标前，它们的原解码位置均不得消失。 -/
structure Retains (s t : Session) : Prop where
  all : s.table.deferred ⊆ t.table.deferred
  backed : s.Backed → t.Backed

theorem visit_retains {s t : Session} {k} (ok : s.visit k = .ok t) : Retains s t := by
  unfold visit at ok
  rcases rootChoice_spec s k with ⟨_,e,_⟩ | e
  · rw [e] at ok
    cases ok
    exact ⟨List.Subset.refl _,fun b => b.accept (List.Subset.refl _) (by simp)⟩
  simp only [e] at ok
  split at ok
  · cases ok
    exact ⟨List.Subset.refl _,fun b => b.accept (List.Subset.refl _) (by simp)⟩
  · cases ok
    exact ⟨List.Subset.refl _,fun b => b.accept (List.Subset.refl _) (by simp)⟩
  · contradiction
  · split at ok
    · contradiction
    · cases ok
      refine ⟨List.Subset.refl _,fun b => b.accept (save_roots ..) ?_⟩
      intro w mem
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      simp [saveDeck]

theorem one_retains {s t : Session} (ok : s.one = .ok t) : Retains s t := by
  unfold one at ok
  split at ok
  · exact visit_retains ok
  · cases ok
    exact ⟨List.Subset.refl _,fun b => b.accept (List.Subset.refl _) (by simp)⟩
  · cases ok
    exact ⟨List.subset_cons_of_subset _ (List.Subset.refl _),
      fun b => b.accept (List.Subset.refl _) (by simp)⟩

theorem advance_retains {s t : Session} {n} (ok : s.advance n = .ok t) : Retains s t := by
  induction n generalizing s with
  | zero => cases ok; exact ⟨List.Subset.refl _,id⟩
  | succ n ih =>
    rw [advance] at ok
    cases step : s.one with
    | error => simp [step,Except.bind] at ok
    | ok u =>
      simp only [step,Except.bind] at ok
      have a := one_retains step
      have b := ih ok
      exact ⟨List.Subset.trans a.all b.all,b.backed ∘ a.backed⟩

theorem deferred_rechecked {s t u next v : Session} {item : Deferred} {n}
    (held : s.pick = .defer item) (one : s.one = .ok t) (batch : t.advance n = .ok u)
    (app : u.resume next = .ok v) : item.page ∈ v.recovery := by
  obtain ⟨_,eq,ds,_⟩ := defer_saved held
  rw [one] at eq
  cases eq
  exact resume_old app (.inl ⟨item,(advance_retains batch).all (by simp [ds]),rfl⟩)

end Joint.Session
