import Protagonist.Main
import Protagonist.Equivalence
import Protagonist.Occurrence
open Joint Lean Rule Rule.Machine

-- 钉住实际入口、原始定义与全称命题的类型。
example : main = Joint.serve := rfl
example (q : Query) (k : String) : Original q k ↔
    ∃ w c s t, Json.parse w = .ok c ∧
      (Flow.beginGame Round.program Round.extra c = .ok s ∧ q.agrees c s = true) ∧
      Reach Round.program s t ∧ exactView q.target t = true ∧ gameKey c = k := Iff.rfl

example (p : Plan) (r : Interpretation p) (k : String) :
    (∃ i hit, checkPage p.q (p.family (diagonal i).cap) (diagonal i) = .ok (some hit) ∧
      gameKey hit.candidate = k) ↔ Original p.q k := union_iff p r k

example (s : Session) (r : Interpretation s.plan) (k : String) :
    (∃ i hit, (Session.one (scan s i)).map Prod.snd = .ok (some hit) ∧
      gameKey hit.candidate = k) ↔ Original s.plan.q k := session_union_iff s r k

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
#print axioms Joint.cachedPage_eq
#print axioms Joint.start_iff
#print axioms Joint.page_total
#print axioms Joint.every_page
#print axioms Joint.transfer
#print axioms Joint.extend_sound
#print axioms Joint.longer
#print axioms Joint.visit
#print axioms Joint.resume
#print axioms Joint.union_iff
#print axioms Joint.session_union_iff
#print axioms Joint.failed_keeps
