import Rules.ProgressClock
import Rules.FriendlyProgressAnyPhase

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine
open Friendly.Evidence.Phase (starts starts_yes)

def plainKeys := "整组推理" :: early
def NoWinner (s : State) := ∀ k, s.pc = pcAt k → k ∈ plainKeys →
  Invariant.items s.now "winners" = []

def condition (h g : E) :=
  sameE g h || starts h g || starts (both h (no Stock.anyDemand)) g

theorem condition_eval {h g lib snap env} (cert : condition h g = true)
    (run : eval lib snap env g = .ok (.b true)) :
    eval lib snap env h = .ok (.b true) := by
  simp only [condition,Bool.or_eq_true] at cert
  rcases cert with (eq|a)|b
  · rw [sameE_eq eq] at run; exact run
  · exact starts_yes a run
  · exact (checked_both (starts_yes b run)).1

def winnerRule (n : Node) (g : E) : Target → Bool
  | .jump k => !plainKeys.contains k ||
    (stableField n "winners" && (plainKeys.contains n.key || condition (empty Round.winNow) g))
  | _ => true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem winner_graph : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun e => winnerRule n e.1 (target e.2))) = true := by decide +kernel

theorem win_when_set {s env result}
    (ready : Invariant.items s.now "winners" ≠ [])
    (run : eval Round.program.library s env Round.winNow = .ok result) :
    s.now.lookup "winners" = some result := by
  rcases or_cond run with ⟨check,_⟩|⟨_,kept⟩
  · obtain ⟨_,_,empty⟩ := Finale.Answers.empty_run check
    rw [f,eval.eq_3,readAt] at empty
    cases look : s.now.lookup "winners" <;> rw [look] at empty
    · contradiction
    · cases empty
      simp [Invariant.items,look] at ready
  · rw [f,eval.eq_3,readAt] at kept
    cases look : s.now.lookup "winners" <;> rw [look] at kept
    · contradiction
    · cases kept; rfl

theorem winner_at {n : Node} (mem : n ∈ Round.program.nodes) {s} :
    (view n.point s).now.lookup "winners" = s.now.lookup "winners" := by
  rw [any_view mem]
  exact window (t := Finale.ownersT) (by decide +kernel)

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}

theorem Transit.preserves_vacancy (e : Transit s t l n env g out)
    (old : NoWinner s) : NoWinner t := by
  intro k pc member
  have shape : winnerRule n.node g (target out) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp winner_graph n.node e.mem) (g,out) e.entry
  simp only [e.jump pc,winnerRule,List.contains_iff_mem.mpr member,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,Bool.or_eq_true] at shape
  obtain ⟨stable,initial|hit⟩ := shape
  · simpa only [Invariant.items,e.unchanged stable] using old _ e.pc (List.contains_iff_mem.mp initial)
  · apply Classical.byContradiction
    intro ne
    obtain ⟨_,_,none⟩ := Finale.Answers.empty_run (condition_eval hit e.guard)
    have current : Invariant.items (view n.node.point s).now "winners" ≠ [] := by
      simpa only [Invariant.items,winner_at e.mem,e.unchanged stable] using ne
    have h := win_when_set current none
    simp [Invariant.items,h] at current

theorem no_winner {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) : NoWinner s := by
  induction reach with
  | initial =>
    have w : first.now.lookup "winners" = some (.many .seq Deal.seatT []) :=
      Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl
    intro _ _ _
    simp [Invariant.items,w]
  | extend prior edge old =>
    obtain ⟨_,_,_,_,e⟩ := transit verified init prior edge
    exact e.preserves_vacancy old

theorem seats_exact {v group} (read : Machine.seats v = .ok group) :
    v = .many .seq Deal.seatT (group.map (V.key "席")) := by
  unfold Machine.seats Machine.keys at read
  split at read
  · rename_i k xs
    by_cases same : "席" = k
    · subst k
      simp only [bne_self_eq_false,Bool.false_eq_true,if_false,pure_bind] at read
      congr 1
      induction xs generalizing group with
      | nil => cases read; rfl
      | cons x xs ih =>
        rw [List.mapM_cons] at read
        obtain ⟨a,one,h⟩ := ok_bind read
        obtain ⟨rest,r,h⟩ := ok_bind h
        cases h
        split at one <;> try contradiction
        split at one <;> try contradiction
        rename_i ok
        cases one
        rw [List.map_cons,ih r,beq_iff_eq.mp ok]
    · simp [same,Bind.bind,Except.bind,MonadExceptOf.throw,Except.error] at read
  · contradiction

theorem ending {lib snap env w pc} (land : Machine.transfer lib snap env [] (.endGame w) = .ok pc) :
    ∃ a as, pc = .finish a as ∧
      eval lib snap env w = .ok (.many .seq Deal.seatT ((a::as).map (V.key "席"))) := by
  rw [Machine.transfer] at land
  obtain ⟨_,e,h⟩ := ok_bind land
  obtain ⟨group,r,h⟩ := ok_bind h
  cases group with
  | nil => contradiction
  | cons a as =>
    cases h
    exact ⟨_,_,rfl,by rw [← seats_exact r]; exact e⟩

end Rule.Progress
