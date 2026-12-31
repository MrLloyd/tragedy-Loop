import Protagonist.SlotPriorOther
import Protagonist.ModuleUseDues

/-! 旧列⑤的每笔数值变动均为正差。护卫消耗不扣密，G3 收支取物理上界三，
    复原清筹只能给出撤下，未写实物时不能产生数值变化。 -/
namespace Joint.SlotPrior
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Ledger Rule.Event.Evidence Joint.Plot
  Joint.ModuleSupport.Real
set_option maxRecDepth 26000
set_option maxHeartbeats 2300000

theorem cap_of_board {r xs z} (ok : z ∈ boardNames) (crew : Crew r)
    (good : Good (Invariant.entityPlaces r) xs) : measure (z,"密") xs ≤ 3 := by
  by_cases seen : (z,"密") ∈ xs.map Prod.fst
  · obtain ⟨⟨c,n⟩,mem,eq⟩ := List.mem_map.mp seen
    change c = _ at eq
    subst c
    rw [measure_of_mem good.single mem]
    rcases (good.domain _ mem).2.2 with card|board
    · obtain ⟨e,member,hit⟩ := List.mem_filterMap.mp card
      obtain ⟨_,name,rfl⟩ := crew.listed _ member
      simp only [Option.some.injEq,V.key.injEq,true_and] at hit
      subst z
      exact False.elim ((by decide : ∀ x ∈ boardNames, x ∉ characterNames) _ ok name)
    · exact board.2.2
  rw [absent seen]
  exact Nat.zero_le _

theorem monotone {r b keys z} (ok : z ∈ boardNames) (crew : Crew r)
    (good : Good (Invariant.entityPlaces r) b.old) (known : Ledger.Support b keys)
    (none : ¬ Adds z (cells b.minus)) :
    measure (z,"密") b.old ≤ measure (z,"密") (b.post keys) := by
  have clear : (z,"密") ∉ b.minus.map Prod.fst := by
    intro mem
    obtain ⟨⟨c,n⟩,m,eq⟩ := List.mem_map.mp mem
    change c = _ at eq
    subst c
    exact none ⟨_,_,_,_,rfl,List.mem_map_of_mem (f:=Ledger.row) m⟩
  rw [ModuleSupport.Notice.Use.pool_read known,Pool.visible,if_pos ok,if_pos rfl,Pool.proposed,net,
    absent clear,Nat.sub_zero]
  exact Nat.le_min.mpr ⟨Nat.le_add_right _ _,cap_of_board ok crew good⟩

open Rule.Death in
theorem protected_guard {lib s env out xs} (z : String)
    (stock : s.now.lookup "tokens" = some (cells xs))
    (run : eval lib s env minusGuards = .ok out) :
    ∃ spent : List V, code (z,"密") ∉ spent ∧ out = cells (xs.flatMap (less spent)) := by
  rw [minusGuards,eval.eq_7] at run
  obtain ⟨_,paid,post⟩ := ok_bind run
  unfold collect at paid
  obtain ⟨_,_,spent,_,rfl,_⟩ := Deal.Evidence.flat_trace paid
  have away : code (z,"密") ∉ spent := by
    intro mem
    obtain ⟨_,_,_,_,_,_,body,seen⟩ := Rule.Ledger.Power.flat_member paid (x:=code (z,"密")) ⟨_,_,_,rfl,mem⟩
    obtain ⟨_,_,_,k,e⟩ := Agree.pair_run (Agree.one_run body seen)
    rw [token,E.key,eval.eq_1] at k
    cases k
    exact (by decide : "密" ≠ "护") (V.key.inj (V.pair.inj e).2).2
  refine ⟨spent,away,Except.ok.inj (post.symm.trans ?_)⟩
  rw [cells,List.map_flatMap]
  unfold cells at stock
  apply Deal.Evidence.flat_rows (Deal.Evidence.field_now stock)
  intro x _ prev
  exact ⟨countT,minus_row_exact lib s env x spent (.many .seq countT prev)⟩


theorem protected_plot {spent : List V} {z} (xs : List Count)
    (away : code (z,"密") ∉ spent) :
    measure (z,"密") xs = measure (z,"密") (xs.flatMap (less spent)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,Ledger.append,head_measure,← ih]
    apply congrArg (· + measure (z,"密") xs)
    by_cases same : x.1 = (z,"密")
    · rw [less,remaining,same,List.count_eq_zero_of_not_mem away,Nat.sub_zero,if_pos rfl]
      by_cases pos : 0 < x.2
      · simp [pos,Ledger.measure]
      · simp [pos,show x.2 = 0 by omega,Ledger.measure]
    · rw [if_neg same,less]
      split <;> simp [Ledger.measure,same]

theorem Changed.ne {r t z xs ys} (h : Changed r t z)
    (a : r.lookup "tokens" = some (cells xs)) (b : t.lookup "tokens" = some (cells ys)) :
    measure (z,"密") xs ≠ measure (z,"密") ys := by
  obtain ⟨_,_,x,y,ne,_⟩ := h
  rw [injective.mp (Option.some.inj (a.symm.trans x)),injective.mp (Option.some.inj (b.symm.trans y))]
  exact ne

theorem Changed.nonempty {r t z} (h : Changed r t z) (blank : t.lookup "tokens" = some (cells [])) :
    False := by
  obtain ⟨_,_,_,y,_,pos⟩ := h
  cases injective.mp (Option.some.inj (y.symm.trans blank))
  exact Nat.lt_irrefl 0 pos

theorem Changed.no_guard {r t z mid b v lib env} (h : Changed r t z)
    (seen : Ledger.Reads mid b) (held : r.lookup "tokens" = some (cells b.old))
    (look : t.lookup "tokens" = some v) (paid : eval lib mid env Death.minusGuards = .ok v) : False := by
  obtain ⟨spent,away,rfl⟩ := protected_guard z seen.old paid
  exact h.ne held look (protected_plot _ away)

theorem Changed.rises {c first s t l z}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (edge : step Round.program s l = .ok t)
    (fs : FSCore s.now) (phase : fifthPhase s) (ok : z ∈ boardNames)
    (h : Changed s.now t.now z) : Rises s t z := by
  obtain ⟨n,env,_,_,e⟩ := Rule.Progress.transit verified init reach edge
  have full := (Invariant.reachable_layout init reach).1
  have valid := List.all_eq_true.mp tokenShapes _ e.mem
  simp only [tokenShape,Bool.and_eq_true,Bool.or_eq_true] at valid
  rcases valid with ⟨w,after⟩ | ⟨⟨_,pre⟩,writers⟩
  · obtain ⟨_,_,a,look⟩ := pre_lookup e.run (Agree.containsWrite_mem w) (by simpa using after)
    obtain ⟨_,_,value⟩ := Event.Bound.call_result clear_link a
    change eval _ _ _ Stock.noCounts = _ at value
    rw [Stock.noCounts,E.empty,eval.eq_1] at value
    cases value
    exact False.elim (h.nonempty look)
  rcases writers with ((fixed|zero)|debit)|sale
  · have same := same_field e.run fixed
    obtain ⟨old,_,held,_⟩ := id h
    exact False.elim (h.ne held (same.trans held) rfl)
  · obtain ⟨_,_,_,_,a,look⟩ := Rule.Source.committed full e.mem e.run e.bound zero
    obtain ⟨_,_,value⟩ := Event.Bound.call_result clear_link a
    change eval _ _ _ Stock.noCounts = _ at value
    rw [Stock.noCounts,E.empty,eval.eq_1] at value
    cases value
    exact False.elim (h.nonempty look)
  · obtain ⟨mid,_,_,d⟩ := Rule.Source.layer full e.mem e.run e.bound (Agree.containsWrite_mem debit)
    obtain ⟨_,seen,old⟩ := frozen_stock full d pre
    obtain ⟨_,a,look⟩ := d.after _ _ (Agree.containsWrite_mem debit)
    obtain ⟨_,_,value⟩ := Event.Bound.call_result ward_link a
    exact False.elim (h.no_guard seen old look value)
  · have write : ∃ q, (q = receipt ∨ q = Rule.Ledger.optional) ∧ ("tokens",q) ∈ n.node.effect.patch := by
      rcases Bool.or_eq_true_iff.mp sale with a|a
      · exact ⟨_,.inl rfl,Agree.containsWrite_mem a⟩
      · exact ⟨_,.inr rfl,Agree.containsWrite_mem a⟩
    obtain ⟨q,kind,w⟩ := write
    obtain ⟨mid,ids,prep,d⟩ := Rule.Source.layer full e.mem e.run e.bound w
    obtain ⟨b,seen,old⟩ := frozen_stock full d pre
    obtain ⟨v,a,look⟩ := d.after _ _ w
    have paths : eval Round.program.library (Rule.Source.view mid) (env ++ n.env) receipt = .ok v ∨
        eval Round.program.library (Rule.Source.view mid) (env ++ n.env) paid = .ok v := by
      rcases kind with rfl|rfl
      · exact .inl a
      · exact Event.Bound.cond_result a
    rcases paths with paidOut|spent
    · obtain ⟨arg,_,value⟩ := Event.Bound.call_result bill_link paidOut
      obtain ⟨xs,keys,eq⟩ := balance_exact seen (suffix Round.program.library bill.key) [(bill.arg,arg)]
      change eval _ _ _ Stock.balances = _ at value
      rw [eq] at value
      cases value
      have spend := seen.minus
      rw [Rule.Source.view,restrict,visible_lookup tokenAccess.2.2] at spend
      have no := no_cost verified init reach e fs phase ok sale d spend
      have crew := (active_scope init reach (Position.reachable_position init reach)).crew
      have good := (reachable_stock init reach).with_old old
      have le := monotone ok crew good keys no
      exact ⟨_,_,old,look,Nat.lt_of_le_of_ne le (h.ne old look)⟩
    · obtain ⟨_,_,value⟩ := Event.Bound.call_result ward_link spent
      exact False.elim (h.no_guard seen old look value)

end Joint.SlotPrior
