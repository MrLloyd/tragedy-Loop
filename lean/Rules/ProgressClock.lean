import Rules.ProgressPhase

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def InitialDate (s : State) :=
  loopN s = 1 ∧ phaseIn s.now earlyNames ∧ ∀ k, s.pc = pcAt k → k ∈ early

def Clocked (s : State) :=
  1 ≤ loopN s ∧ loopN s ≤ loopsN s ∧ dayN s ≤ daysN s ∧ (dayN s = 0 → InitialDate s)

theorem initial_clock {c first} (init : Flow.beginGame Round.program Round.extra c = .ok first) :
    Clocked first := by
  have a : first.now.lookup "loop" = some (.n 1) :=
    Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
  have b : first.now.lookup "day" = some (.n 0) :=
    Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
  have d : first.now.lookup "phase" = some (.key "文本" "开局") :=
    Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
  have time : loopN first = 1 := by simp [loopN,Invariant.nat,a]
  have zero : dayN first = 0 := by simp [dayN,Invariant.nat,b]
  have limits := positive_limits init (.initial)
  refine ⟨by omega,by omega,by omega,fun _ => ⟨time,⟨"开局",by decide,d⟩,?_⟩⟩
  intro k pc
  have key := same_pc (pc.symm.trans (Finale.initial_control init).2)
  subst k
  decide

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}

theorem Transit.zero_clock (e : Transit s t l n env g out)
    (old : InitialDate s) (now : dayN t = 0) : InitialDate t := by
  have shape : earlyControl n.node g (target out) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp early_graph n.node e.mem) (g,out) e.entry
  have source := old.2.2 _ e.pc
  simp only [earlyControl,List.contains_iff_mem.mpr source,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,Bool.or_eq_true] at shape
  have contradiction : t.now.lookup "day" ≠ some (.n 1) := by
    intro h
    simp [dayN,Invariant.nat,h] at now
  obtain ⟨hold,branches⟩ := shape
  rcases branches with (automatic|⟨choose,notReady⟩)|⟨dest,phase⟩
  · obtain ⟨_,write,atDay⟩ := e.write automatic
    rw [E.n,eval.eq_1] at write
    cases write
    exact False.elim (contradiction atDay)
  · obtain ⟨_,write,atDay⟩ := e.write choose
    have test := e.guard
    rw [sameE_eq notReady] at test
    have noVote := Event.Evidence.flip_exact (b := Flow.x) (.inl rfl) test
    rw [requestDay,Death.eval_cond noVote,if_neg (by decide),E.n,eval.eq_1] at write
    cases write
    exact False.elim (contradiction atDay)
  · refine ⟨?_,e.early_phase old.2.1 phase,?_⟩
    · simpa only [loopN,Invariant.nat,e.unchanged hold] using old.1
    · intro k pc
      rw [e.jump pc] at dest
      exact List.contains_iff_mem.mp dest

theorem Transit.clock (e : Transit s t l n env g out)
    (full : Complete Round.program.schema (snapshot s)) (positive : 0 < daysN s)
    (old : Clocked s) : Clocked t := by
  have turn := e.loop_advance full
  have date := e.day_advance full
  obtain ⟨a,b⟩ := limit_fixed e.raw
  exact ⟨Nat.le_trans old.1 turn.1,a.symm ▸ turn.2.1 old.2.1,
    b.symm ▸ date.1 old.2.2.1 positive,fun now => e.zero_clock (old.2.2.2 (date.2.1 now)) now⟩

theorem reachable_clock {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) : Clocked s := by
  induction reach with
  | initial => exact initial_clock init
  | extend prev edge old =>
    obtain ⟨_,_,_,_,e⟩ := transit verified init prev edge
    exact e.clock (Invariant.reachable_layout init prev).1 (positive_limits init prev).2 old

theorem clock_H {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) : Invariant.Clock s.now := by
  obtain ⟨a,b,d,zero⟩ := reachable_clock verified init reach
  refine ⟨a,b,d,?_⟩
  intro h
  obtain ⟨z,⟨name,m,ok⟩,_⟩ := zero h
  refine ⟨z,?_⟩
  simp only [earlyNames,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl <;> simp [ok]

end Rule.Progress
