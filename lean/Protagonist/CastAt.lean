import Protagonist.CastAddress
import Protagonist.RawProof

namespace Joint.CastStage
open Lean Rule SlotRelation Rule.Space.Safety

abbrev Contains (t r : Row) := ∀ k x, (k,x) ∈ t → r.lookup k = some x

theorem copied {σ : Schema} {w : Rule.View} {r t : Row} {k x msg}
    (sub : Contains t r)
    (m : need msg ((visibleRow σ 0 w t).lookup k) = .ok x) :
    need msg ((visibleRow σ 0 w r).lookup k) = .ok x := by
  cases e : (visibleRow σ 0 w t).lookup k with
  | none => rw [e] at m; contradiction
  | some v =>
    rw [e] at m
    cases m
    obtain ⟨g,rmem⟩ := read_scope (RawSupport.lookup_mem e)
    obtain ⟨ty,grant⟩ := Option.isSome_iff_exists.mp g
    rw [visible_lookup grant,sub _ _ rmem]
    rfl

theorem view_contains {t r : Row} (sub : Contains t r) :
    PartialRead.Extends (SlotValid.view t) (SlotValid.view r) := by
  intro w k x hit
  cases w with
  | now => exact copied sub hit
  | frozen | past => exact hit

theorem shot_contains {t r : Row} (sub : Contains t r) :
    PartialRead.Extends (FirstSupport.shot t) (FirstSupport.shot r) := by
  intro w k x hit
  cases w with
  | now => exact copied sub hit
  | frozen => exact copied (w := .frozen) (σ := Round.program.schema) (k := k) sub hit
  | past => exact hit

theorem public_kept {t r c root q} (sub : Contains t r)
    (legal : Casting.parse c = .ok r) (init : Start q c root) :
    FirstSupport.keep q t = true :=
  FirstSupport.agrees init.2 fun w k x h =>
    RawSupport.extends_initial init.1 legal w k x (shot_contains sub w k x h)

theorem located {ts i t k} (pos : atPage ts i = some (t,k)) : t ∈ ts := by
  unfold atPage at pos
  split at pos
  · contradiction
  · simp only [Bind.bind,Option.bind_eq_some] at pos
    obtain ⟨p,mem,eq⟩ := pos
    split at eq
    · cases eq
      exact List.mem_of_getElem? mem
    · contradiction

theorem panel_branch {p : Plan} {cap : Nat} {t : Panel} (mem : t ∈ p.panels cap) :
    t.candidates = Make.branch p.seed t.input.roster t.input.p cap t.input.allowed := by
  have same : p.panels cap = panels p.seed p.plans p.allowed cap := by
    unfold Plan.panels
    split
    · rename_i h
      rw [p.first.correct,beq_iff_eq.mp h]
    · rfl
  rw [same] at mem
  obtain ⟨r,_,m⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
  rfl

/-- H、F 和恢复页共用原始交错下标。下面两条结论均不经过 U。 -/
theorem select_sound {o : Origin} {q : Query} {cap i j}
    (hit : Session.selectCandidate q o cap i = some (some j)) :
    (o.plan.family (if o.shared.isSome then 0 else cap)).get i = some j :=
  retained (fun g i => Receipt.keep q.target &&
    keep o.plan.seed (if o.shared.isSome then 0 else cap) (Session.observations q)
      (FirstSupport.keep q) g i) _ _ _ hit

theorem select_kept {o : Origin} {q : Query} {cap i j root}
    (got : (o.plan.family (if o.shared.isSome then 0 else cap)).get i = some j)
    (init : Start q j root)
    (order : Receipt.keep q.target = true)
    (support : let c := if o.shared.isSome then 0 else cap
               ∀ t k, atPage (o.plan.panels c) i = some (t,k) →
                 ∀ d, Decoded o.plan.seed t.input c k d → d.json o.plan.seed t.input = j →
                 ObservationSupport t.input d (Session.observations q) ∧
                 ∃ r, Casting.parse j = .ok r ∧ CastSupport o.plan.seed t.input d r ∧
                   Contains (dated o.plan.seed t.input d.ordered) r) :
    Session.selectCandidate q o cap i = some (some j) := by
  apply survives (fun g i => Receipt.keep q.target &&
    keep o.plan.seed (if o.shared.isSome then 0 else cap) (Session.observations q)
      (FirstSupport.keep q) g i) _ _ _ got
  intro t k pos
  unfold Plan.family at got
  rw [← atPage_eq,pos] at got
  change t.candidates.get k = some j at got
  have e := panel_branch (located pos)
  rw [e] at got
  apply Bool.and_eq_true_iff.mpr
  refine ⟨order,?_⟩
  apply keep_original got
  intro d dec eq
  obtain ⟨read,r,legal,sup,sub⟩ := support t k pos d dec eq
  exact ⟨read,public_kept sub legal init,r,sup⟩

end Joint.CastStage
