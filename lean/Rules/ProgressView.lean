import Rules.ProgressEligible
import Rules.ProgressAddress
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def view (pt : Nat) (s : State) := restrict Round.program.schema pt (snapshot s)

theorem state_read {s : State} {key t pt} (covered : Complete Round.program.schema (snapshot s))
    (h : grant Round.program.schema pt .now key = some t) :
    ∃ x, s.now.lookup key = some x ∧ Typed x t := by
  obtain ⟨field,found,eq⟩ := permission h
  rw [eq]
  exact covered.1 _ _ found

theorem window {s : State} {key t pt}
    (h : grant Round.program.schema pt .now key = some t) :
    (view pt s).now.lookup key = s.now.lookup key :=
  visible_lookup h _

theorem immutable_view {c first s r k t} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (legal : Casting.parse c = .ok r) (reachable : Reach Round.program first s)
    (key : k ∈ Casting.layout.map Prod.fst) (read : grant Casting.schema 0 .now k = some t) :
    (validView r).now.lookup k = s.now.lookup k :=
  (visible_lookup read _).trans (Invariant.config_at_reach init legal reachable key).symm

theorem parsed {c first} (init : Flow.beginGame Round.program Round.extra c = .ok first) :
    ∃ r, Casting.parse c = .ok r ∧ Valid r := by
  unfold Flow.beginGame at init
  obtain ⟨r,legal,_⟩ := ok_bind init
  exact ⟨r,legal,((Casting.legal_iff c r).mp legal).2⟩

def Qualifies (s : Snapshot) := ∀ {env out},
  eval Round.program.library s env (expr "LL.资格") = .ok out → ∃ p, Has (.key "席" p) out

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem reaches_qualified {c first s} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) : Qualifies (view 83 s) := by
  have full := (Invariant.reachable_layout init reachable).1
  have main : grant Round.program.schema 83 .now "y" = some ruleT := by decide +kernel
  have side : grant Round.program.schema 83 .now "x" = some (.many .seq ruleT) := by decide +kernel
  have letters : grant Round.program.schema 83 .now "letters" = some Finale.lettersT := by decide +kernel
  obtain ⟨y,hy,_⟩ := state_read full main
  obtain ⟨x,hx,tx⟩ := state_read full side
  obtain ⟨rest,rfl,_⟩ := typed_many tx
  obtain ⟨xs,h,latin,_⟩ := (reachable_letters init reachable).2
  obtain ⟨r,legal,valid⟩ := parsed init
  have good := survivors valid
    ((immutable_view (k := "y") (t := ruleT) init legal reachable (by decide) (by decide)).trans hy)
    ((immutable_view (k := "x") (t := seqT ruleT) init legal reachable (by decide) (by decide)).trans hx)
  intro env out run
  exact eligibility_ne ((window letters).trans h) ((window main).trans hy)
    ((window side).trans hx) latin good run

end Rule.Progress
