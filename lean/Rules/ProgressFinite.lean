import Rules.ProgressHeight
namespace Rule.Progress
open Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def Gate (s : State) := ∃ k ∈ stops, s.pc = pcAt k
def Working (s : State) := Off s ∧ s.pc ≠ pcAt "妹妹内调"
def Rest (t s : State) := LocalEdge s t
def Safe (s : State) := Acc Rest s

theorem Leg.trans {s u t} (path : Leg s u) (later : Leg u t) : Leg s t := by
  induction path with
  | halt => exact later
  | step off edge _ ih => exact .step off edge (ih later)

theorem not_gate {s} (no : ¬ Gate s) : Off s := fun k m pc => no ⟨k,m,pc⟩

def localHeight (s : State) :=
  match s.pc with
  | .live (.run f) _ => height f.address + 1
  | _ => 0

def innerRank (s : State) := (localHeight s,Event.Evidence.repeatRank s)
def bySegment := invImage innerRank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)

theorem inside_drop {c first s t l} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (work : Working s)
    (edge : step Round.program s l = .ok t) : bySegment.rel t s := by
  change Prod.Lex (· < ·) (· < ·) (innerRank t) (innerRank s)
  rw [Prod.lex_def]
  obtain ⟨n,_,_,_,e⟩ := transit verified init reach edge
  have source : localHeight s = height n.node.key + 1 := by rw [localHeight,e.pc]; rfl
  rcases (Finale.round_prefix init (.extend reach edge)).2 with ⟨k,pc⟩|⟨_,_,done⟩
  · have dest : localHeight t = height k + 1 := by rw [localHeight,pc]; rfl
    have rule := List.all_eq_true.mp heights_graph _ e.arc
    simp only [inside,e.jump pc,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,
      decide_eq_true_eq] at rule
    rcases rule with ((bad|sister)|lower)|⟨same,repeated⟩
    · exact False.elim (work.1 _ bad e.pc)
    · exact False.elim (work.2 (e.pc.trans (congrArg pcAt sister)))
    · exact .inl (by change localHeight t < localHeight s; omega)
    · have old := e.pc.trans (congrArg pcAt same)
      refine .inr ⟨?_,Event.Evidence.repeat_reduces verified init reach old repeated edge pc⟩
      change localHeight t = localHeight s
      rw [source,dest,same]
  · left
    change localHeight t < localHeight s
    rw [source,localHeight,done]
    exact Nat.zero_lt_succ _

theorem before_sister {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (boundary : ∀ t, Leg s t → ¬ Working t → Safe t) : Safe s := by
  induction s using bySegment.wf.induction with
  | h s ih =>
    by_cases work : Working s
    · apply Acc.intro
      rintro t ⟨l,edge⟩
      have raw := (reviewStep_iff.mp edge).1
      exact ih _ (inside_drop verified init reach work raw) (.extend reach raw)
        (fun u path => boundary u (.step work.1 edge path))
    · exact boundary _ (.halt s) work

def SingleCall (first : State) :=
  ∀ {s m t l}, Reach Round.program first s → s.pc = pcAt "妹妹内调" →
    reviewStep Round.program s Round.policy l = .ok m → Leg m t → t.pc ≠ pcAt "妹妹内调"

theorem to_boundary {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (unique : SingleCall first) (reach : Reach Round.program first s)
    (boundary : ∀ t, Leg s t → Gate t → Safe t) : Safe s := by
  apply before_sister verified init reach
  intro t path notInside
  by_cases gate : Gate t
  · exact boundary _ path gate
  have off := not_gate gate
  have key : t.pc = pcAt "妹妹内调" := Classical.byContradiction (fun ne => notInside ⟨off,ne⟩)
  have prev := path.reachable reach
  apply Acc.intro
  rintro m ⟨l,step⟩
  apply before_sister verified init (.extend prev (reviewStep_iff.mp step).1)
  intro u leg stopped
  have notSister := unique prev key step leg
  have next : Gate u := Classical.byContradiction (fun h => stopped ⟨not_gate h,notSister⟩)
  exact boundary _ (path.trans (.step off step leg)) next

def Decreases (first : State) {α : Type} (order : WellFoundedRelation α) (rank : State → α) :=
  ∀ {s m t l}, Reach Round.program first s → Gate s →
    reviewStep Round.program s Round.policy l = .ok m → Leg m t → Gate t →
    order.rel (rank t) (rank s)

theorem effective_accessible {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (unique : SingleCall first) (reach : Reach Round.program first s)
    {α : Type} {order : WellFoundedRelation α} {rank : State → α}
    (down : Decreases first order rank) : Safe s := by
  have stopsSafe : ∀ t, Reach Round.program first t → Gate t → Safe t := by
    intro t
    induction t using (invImage rank order).wf.induction with
    | h t ih =>
      intro arrived entry
      apply Acc.intro
      rintro m ⟨l,edge⟩
      have raw := (reviewStep_iff.mp edge).1
      apply to_boundary verified init unique (.extend arrived raw)
      intro u leg target
      exact ih u (down arrived entry edge leg target) (leg.reachable (.extend arrived raw)) target
  exact to_boundary verified init unique reach (fun t leg => stopsSafe t (leg.reachable reach))

theorem no_infinite {run : Nat → State} (safe : Safe (run 0))
    (path : ∀ n, LocalEdge (run n) (run (n+1))) : False := by
  generalize start : run 0 = s at safe
  have impossible : ∀ x, Safe x → ∀ n, run n ≠ x := by
    intro x acc
    induction acc with
    | intro x _ ih =>
      intro n eq
      subst x
      exact ih _ (path n) (n+1) rfl
  exact impossible _ safe 0 start

end Rule.Progress
