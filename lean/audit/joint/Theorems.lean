import Protagonist.Main
import Protagonist.Projection
import Protagonist.Occurrence
open Joint Lean Rule Rule.Machine

-- 钉住实际入口、原始定义与全称命题的类型。
example : main = Joint.serve := rfl
example (q : Query) (k : String) : Original q k ↔
    ∃ w c s t, Json.parse w = .ok c ∧
      (Flow.beginGame Round.program Round.extra c = .ok s ∧ q.agrees c s = true) ∧
      Reach Round.program s t ∧ exactView q.target t = true ∧ gameKey c = k := Iff.rfl

example (s : Session) (ok : s.Covered) (w : String) (ls : List Label) :
    (∃ n t reply, s.run n = .ok (t,reply) ∧
      ∃ x ∈ t.saved, x.writing = w ∧ x.state.log.map Event.label = ls) ↔
    ∃ j start last, Json.parse w = .ok j ∧
      (Flow.beginGame Round.program Round.extra j = .ok start ∧ s.plan.q.agrees j start = true) ∧
      replay Round.program start ls = .ok last ∧ exactView s.plan.q.target last = true :=
  per_history ok w ls

example (s : Session) (ok : s.Covered) (k : String) :
    (∃ n t reply, s.run n = .ok (t,reply) ∧ k ∈ t.keys) ↔ Original s.plan.q k :=
  Session.key_union_iff ok k

example (o : Switches) (h : Target) (s : State) (d : Nat) (law : PlacementLaw h s) :
    (search o h s d).hit.isSome = true ↔ ∃ ls t, List.length ls ≤ d ∧
      replay Round.program s ls = .ok t ∧ exactView h t = true := by
  rw [search_iff law]
  exact exists_comm

#print axioms Joint.visible_observe
#print axioms Joint.fits_of_replay
#print axioms Joint.Family.injections_perm
#print axioms Joint.Matching.mask_iff
#print axioms Joint.Matching.remaining_iff
#print axioms Joint.Matching.keeps
#print axioms Joint.Matching.head_support
#print axioms Joint.Matching.assignment_iff
#print axioms Joint.Matching.enabled_iff_late_filter
#print axioms Joint.assemble_exact
#print axioms Joint.Support.preserve
#print axioms Joint.Support.propagate_iff
#print axioms Joint.Cards.rows_exact
#print axioms Joint.Cards.reduce_iff
#print axioms Joint.choicesWith_exact
#print axioms Joint.Occurrence.inter_iff
#print axioms Joint.Occurrence.together_iff
#print axioms Joint.Occurrence.alternatives_iff
#print axioms Joint.Occurrence.limit_iff
#print axioms Joint.Occurrence.contains_iff
#print axioms Joint.Occurrence.interval_support
#print axioms Joint.search_sound
#print axioms Joint.search_iff
#print axioms Joint.total
#print axioms Joint.fair
#print axioms Joint.writing_surj
#print axioms Joint.start_iff
#print axioms Joint.begin_total
#print axioms Joint.transfer
#print axioms Joint.forest_sound
#print axioms Joint.forest_complete
#print axioms Joint.forest_fast_complete
#print axioms Joint.forest_total
#print axioms Joint.forest_labels
#print axioms Joint.checked_ok
#print axioms Joint.examine_ok
#print axioms Joint.suggest_ok
#print axioms Joint.Session.batch_ok
#print axioms Joint.universal_iff
#print axioms Joint.restore_path
#print axioms Joint.per_history
#print axioms Joint.additions_iff
#print axioms Joint.additions_unique
#print axioms Joint.report_iff
#print axioms Joint.failed_keeps
#print axioms Rule.Installed.starts
#print axioms Rule.Installed.initial
#print axioms Rule.reachable_modes
#print axioms Rule.reachable_progress
