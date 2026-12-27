import Rules.DealSafetyRound
import Rules.FinaleRound
namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost Machine

theorem allowed_landing {lib s env tail out k next} (safe : allowed k (target out) = true)
    (landed : Machine.transfer lib s env tail out = .ok (pcAt next)) :
    allowed k (.jump next) = true := by
  match out with
  | .push (.unit ⟨_,[]⟩) => cases landed; exact safe
  | .endGame _ =>
    rw [Machine.transfer] at landed
    obtain ⟨_,_,h⟩ := ok_bind landed
    obtain ⟨seats,_,h⟩ := ok_bind h
    cases seats <;> cases h
  | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => contradiction

theorem remaining_play {n : Node} (shape : patchShape n = true)
    (changed : writer n.key ≠ .unchanged)
    (notOther : ¬(writer n.key = .deal ∨ writer n.key = .grant ∨
      writer n.key = .reveal ∨ writer n.key = .clear)) :
    Playing n.key ∧ "leader" ∉ (n.effect.pre ++ n.effect.patch).map Prod.fst := by
  have place : Playing n.key := by
    apply Classical.byContradiction
    intro missing
    simp only [Playing,List.mem_cons,List.not_mem_nil,or_false,not_or] at missing
    simp only [writer,beq_iff_eq,if_neg missing.1,if_neg missing.2.1,
      if_neg missing.2.2.1,if_neg missing.2.2.2] at changed notOther
    split at changed <;> simp_all
    all_goals split at changed <;> simp_all
    all_goals split at changed <;> simp_all
    all_goals split at changed <;> simp_all
  refine ⟨place,?_⟩
  unfold patchShape at shape
  cases h : writer n.key <;> simp [h] at notOther changed shape ⊢ <;> assumption

theorem step_locations {s l t key next} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt key)
    (old : ReadyAt s key) (edge : step Round.program s l = .ok t) (nextPC : t.pc = pcAt next) :
    ReadyAt t next := by
  obtain ⟨n,norm,_,exec⟩ := edge_iff.mp edge
  obtain ⟨f,source,member,eq,_,_⟩ := normalized_offer norm
  rw [pc] at source
  unfold pcAt at source
  have name := Control.Work.run.inj (Control.Cursor.live.inj source).1
  rw [← name] at eq
  change n.node.key = key at eq
  subst key
  obtain ⟨shape,exits⟩ := actual_shape member
  obtain ⟨g,out,env,hit,landed⟩ := exit_used exec
  rw [nextPC] at landed
  have allowed := allowed_landing (exits g out hit) landed
  by_cases stable : writer n.node.key = .unchanged
  · obtain ⟨xs,held,prior⟩ := old
    exact unchanged exec shape held prior allowed stable
  by_cases ordinary : writer n.node.key = .deal ∨ writer n.node.key = .grant ∨
      writer n.node.key = .reveal ∨ writer n.node.key = .clear
  · obtain ⟨xs,held,prior⟩ := old
    obtain ⟨ys,look⟩ := actual_zones zones_layout (step_complete full edge)
    exact ⟨ys,look,changed verified exec shape held look prior allowed ordinary⟩
  obtain ⟨play,fixed⟩ := remaining_play shape stable ordinary
  obtain ⟨dst,here,after⟩ := (live_placement verified full pc old play).2 l t edge (untouched exec fixed)
  rw [nextPC] at here
  cases here
  exact after

theorem reachable_locations {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) :
    ∀ k, s.pc = pcAt k → ReadyAt s k := by
  induction reachable with
  | initial =>
    intro k pc
    rw [(Finale.initial_control init).2] at pc
    cases pc
    obtain ⟨xs,held⟩ := actual_zones zones_layout (Invariant.initial_full init)
    exact ⟨xs,held,trivial⟩
  | @extend s t l prev edge ih =>
    intro next p
    obtain ⟨full,tape⟩ := Invariant.reachable_layout init prev
    rcases tape_plain Finale.round_flat tape with ⟨key,here⟩|⟨a,b,finish⟩
    · exact step_locations verified full here (ih key here) edge p
    · have ended : outcome s = some (a::b) := by simp [outcome,finish]
      exact False.elim ((terminal ended).2 l t edge)

/-- 对一切合法制作、所有玩家输入和抽取历史中的实际可达放置点，
    域非空，且域成员恰好是有真实后继的输入。 -/
theorem reachable_placement {c first s k} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pc : s.pc = pcAt k)
    (play : Playing k) : Progress Round.program s := by
  have ready := reachable_locations verified init reachable k pc
  exact (live_placement verified (Invariant.reachable_layout init reachable).1 pc ready play).1

end Rule.Deal.Evidence
