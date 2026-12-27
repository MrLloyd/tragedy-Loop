import Rules.FriendlyRequestsRevive

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

theorem last_only {k n} (keys : k = "友好复活提交" ∨ k = "异界复活") (here : n ∈ incoming k)
    (p : n.point = 211) (written : singleWrite n "adds" (reviveAdd (treeArg 0))) :
    n.offer = .select ownerGroup (asLabels "复活" (singletonArgs atEnd)) := by
  rcases keys with rfl|rfl
  · rw [show incoming "友好复活提交" = [slot 18,slot 19] by rfl] at here
    rcases List.mem_cons.mp here with a|b
    · rw [a] at written
      have bad : singleWrite (slot 18) "adds" (reviveAdd (treeArg 0)) = false := by decide +kernel
      rw [bad] at written; contradiction
    · rw [List.mem_singleton.mp b]; rfl
  · rw [show incoming "异界复活" = [slot 22] by rfl,List.mem_singleton] at here
    rw [here] at p
    exact False.elim ((by decide : (slot 22).point ≠ 211) p)

theorem revive_graph {k} (keys : k = "友好复活提交" ∨ k = "异界复活") :
    (incoming k).all revivalAddress := by rcases keys with rfl|rfl <;> decide +kernel

theorem revived_ready {c first s b k}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s)
    (scope : ∀ t, Reach program first t → Scope t.now) (pc : s.pc = pcAt k)
    (keys : k = "友好复活提交" ∨ k = "异界复活")
    (r : Reads (Source.view (snapshot s)) b) :
    Requests (Invariant.entityPlaces s.now) b := by
  cases reach with
  | initial =>
    have no : "首队长" ≠ k := by rcases keys with rfl|rfl <;> decide
    exact False.elim (no (same_pc ((initial_pc init).symm.trans pc)))
  | @extend u s l prior edge =>
    obtain ⟨n,env,g,out,e⟩ := ticket verified init prior edge
    have full := (Invariant.reachable_layout init prior).1
    have graph := revive_graph keys
    have shape := List.all_eq_true.mp graph _ (incoming_of e.toTransit pc)
    simp only [revivalAddress,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at shape
    have point : n.node.point = 202 ∨ n.node.point = 211 := by
      rcases shape.2 with (⟨⟨p,_⟩,_⟩|⟨⟨p,_⟩,_⟩)|⟨p,_⟩ <;> simp [p]
    have roster : grant program.schema n.node.point .now "roster" = some (.many .seq castT) := by
      rcases point with p|p <;> rw [p] <;> decide +kernel
    obtain ⟨good,seen⟩ := roster_live (scope _ prior) full roster
      (by rcases point with p|p <;> rw [p] <;> decide +kernel)
      (by rcases point with p|p <;> rw [p] <;> decide +kernel)
    have same : (atPoint u n.node.point).now.lookup "roster" = s.now.lookup "roster" :=
      (visible_lookup roster _).trans (e.unchanged shape.1).symm
    rw [← places_same same]
    have make : ∀ term, singleWrite n.node "adds" (reviveAdd term) →
        eval program.library (atPoint u n.node.point) env (reviveAdd term) = .ok (cells b.plus) := by
      intro term wrote
      obtain ⟨_,ev,look⟩ := e.write wrote
      rw [(read_field r).2.1] at look
      cases look
      rw [e.empty,List.append_nil] at ev
      exact ev
    have active := e.active
    apply certified_requests (r := (atPoint u n.node.point).now)
    rcases shape.2 with (⟨⟨_,guard⟩,written⟩|⟨⟨_,guard⟩,written⟩)|⟨p,written⟩
    · rw [sameE_eq guard] at active
      exact revival good seen (alien active) (by decide +kernel) (by decide +kernel) (make _ written)
    · rw [sameE_eq guard] at active
      exact revival good seen (retained good active) (by decide +kernel) (by decide +kernel) (make _ written)
    · have sel := last_only keys (incoming_of e.toTransit pc) p written
      obtain ⟨x,_,rfl,body,hit⟩ := e.selected _ _ sel
      exact revival good seen (reissued good body hit) (by decide +kernel) (by decide +kernel) (make _ written)

end Rule.Ledger.Friend
