import Rules.ProgressRouteRank
namespace Rule.Progress
open Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def loopsLeft (s : State) := loopsN s - loopN s
def daysLeft (s : State) := daysN s - dayN s

theorem leg_loops {c first s t} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (path : Leg s t) : loopsLeft t ≤ loopsLeft s := by
  induction path with
  | halt => exact Nat.le_refl _
  | step _ edge _ ih =>
    have raw := (reviewStep_iff.mp edge).1
    obtain ⟨_,_,_,_,e⟩ := transit verified init reach raw
    apply Nat.le_trans (ih (.extend reach raw))
    have le := (e.loop_advance (Invariant.reachable_layout init reach).1).1
    unfold loopsLeft
    rw [(limit_fixed raw).1]
    omega

def shifts := ["五任意","六友好","九任意","换日"]

theorem day_no_reset {s : State} {k} (pc : s.pc = pcAt k)
    (before : k ∈ stops ∨ ∃ d ∈ shifts, d ∈ fronts k) :
    s.pc ≠ pcAt "商议" ∧ s.pc ≠ pcAt "复原" := by
  constructor <;> intro eq <;> have name := same_pc (pc.symm.trans eq) <;> subst k
  all_goals
    rcases before with impossible|⟨d,inShift,seen⟩
    · exact (by decide : _ ∉ stops) impossible
    · simp only [shifts,List.mem_cons,List.not_mem_nil,or_false] at inShift
      rcases inShift with rfl|rfl|rfl|rfl <;> exact (by decide : _ ∉ fronts _) seen

theorem leg_days {c first s t d} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (path : Leg s t)
    (dest : t.pc = pcAt d) (kind : d ∈ shifts) : daysLeft t ≤ daysLeft s := by
  have subset : shifts ⊆ stops := by decide
  induction path with
  | halt => exact Nat.le_refl _
  | step off edge path ih =>
    have raw := (reviewStep_iff.mp edge).1
    obtain ⟨n,_,_,_,e⟩ := transit verified init reach raw
    apply Nat.le_trans (ih (.extend reach raw) dest)
    have front := path_front verified init reach (.step off edge path) e.pc dest (subset kind)
    have ne := day_no_reset e.pc (.inr ⟨_,kind,front⟩)
    have le := (e.day_advance (Invariant.reachable_layout init reach).1).2.2.2 ne.1 ne.2
    unfold daysLeft
    rw [(limit_fixed raw).2]
    omega

abbrev Triple := Nat × Nat × Nat
abbrev Quota := Nat × Triple
def tripleOrder := Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)
def quotaOrder := Prod.lex Nat.lt_wfRel tripleOrder

abbrev Ordinal := Nat × Nat × Nat × Nat × Quota
def order := Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel
  (Prod.lex Nat.lt_wfRel quotaOrder)))

def score (budget : State → Quota) (s : State) : Ordinal :=
  let k := match s.pc with | .live (.run f) _ => f.address | _ => ""
  (loopsLeft s,chapter k,if chapter k == 2 then daysLeft s else 0,turnOrder k,budget s)

def Accounts (first : State) (budget : State → Quota) :=
  ∀ {s m t l k j}, Reach Round.program first s → s.pc = pcAt k → k ∈ stops →
    reviewStep Round.program s Round.policy l = .ok m → m.pc = pcAt j →
    Leg m t → t.pc = pcAt k → returns k j = true → quotaOrder.rel (budget t) (budget s)

theorem chapter_day {k} (mem : k ∈ stops) (key : chapter k = 2) : k ∈ shifts := by
  simp only [stops,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction

theorem ordered_decrease {c first s m t l k j d}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (src : s.pc = pcAt k) (ks : k ∈ stops)
    (edge : reviewStep Round.program s Round.policy l = .ok m) (mid : m.pc = pcAt j)
    (path : Leg m t) (dest : t.pc = pcAt d) (ds : d ∈ stops)
    {budget} (cost : Accounts first budget) :
    order.rel (score budget t) (score budget s) := by
  have raw := (reviewStep_iff.mp edge).1
  have later := Reach.extend reach raw
  have kinds := eligible_hop verified init reach src ks raw mid path dest ds
  have full := (Invariant.reachable_layout init reach).1
  obtain ⟨_,_,_,_,one⟩ := transit verified init reach raw
  obtain ⟨le,_,passed⟩ := one.loop_advance full
  have old := reachable_clock verified init reach
  have loopLe := leg_loops verified init later path
  obtain ⟨sameRound,sameDay⟩ := limit_fixed raw
  have available := old.2.1
  have delay := old.2.2.1
  unfold loopsLeft at loopLe
  change Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·)
    (Prod.Lex (· < ·) quotaOrder.rel))) _ _
  simp only [score,src,dest,pcAt,Prod.lex_def]
  rcases Nat.lt_or_ge (loopsLeft t) (loopsLeft s) with lower|other
  · exact .inl lower
  have eq : loopsLeft t = loopsLeft s := by unfold loopsLeft at other ⊢; omega
  refine .inr ⟨eq,?_⟩
  simp only [ordered,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at kinds
  rcases kinds with ((⟨rfl,after⟩|lower)|⟨⟨a,b⟩,advance⟩)|⟨rfl,cycle⟩
  · have change := passed src (by rcases after with rfl|rfl; exact .inl mid; exact .inr mid)
    unfold loopsLeft at eq
    omega
  · exact .inl lower
  · refine .inr ⟨b.trans a.symm,?_⟩
    have shift := chapter_day ds b
    have upper := (one.day_advance full).1 delay (positive_limits init reach).2
    obtain ⟨_,_,strict,mono⟩ := one.day_advance full
    have avoid := day_no_reset src (.inl ks)
    have monotone := mono avoid.1 avoid.2
    have possible := leg_days verified init later path dest shift
    simp only [a,b,beq_self_eq_true,if_true]
    rcases advance with ⟨rfl,rfl⟩|phase
    · have rise := strict src mid
      left
      unfold daysLeft at possible ⊢
      omega
    · rcases Nat.lt_or_ge (daysLeft t) (daysLeft s) with lt|ge
      · exact .inl lt
      · refine .inr ⟨?_,.inl phase⟩
        unfold daysLeft at possible ge ⊢
        omega
  · refine .inr ⟨rfl,?_⟩
    by_cases shift : chapter k = 2
    · have level := chapter_day ks shift
      have avoid := day_no_reset src (.inl ks)
      have monotone := (one.day_advance full).2.2.2 avoid.1 avoid.2
      have possible := leg_days verified init later path dest level
      simp only [shift,beq_self_eq_true,if_true]
      rcases Nat.lt_or_ge (daysLeft t) (daysLeft s) with lt|ge
      · exact .inl lt
      · refine .inr ⟨?_,.inr ⟨trivial,cost reach src ks edge mid path dest cycle⟩⟩
        unfold daysLeft at possible ge ⊢
        omega
    · have outside : (chapter k == 2) = false := by simp [shift]
      simp only [outside,Bool.false_eq_true,if_false]
      exact .inr ⟨trivial,.inr ⟨trivial,cost reach src ks edge mid path dest cycle⟩⟩

theorem reduces {c first budget}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (cost : Accounts first budget) : Decreases first order (score budget) := by
  rintro s m t l reach ⟨k,ks,src⟩ edge path ⟨d,ds,dest⟩
  obtain ⟨j,mid⟩ := path.live init (.extend reach (reviewStep_iff.mp edge).1) dest
  exact ordered_decrease verified init reach src ks edge mid path dest ds cost

end Rule.Progress
