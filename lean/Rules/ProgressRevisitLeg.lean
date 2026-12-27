import Rules.ProgressRevisitReply

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000


open Rule.Progress (openRoom returnsTo SameReading still_step)

def Pending (s : State) (j : String) : Prop :=
  Granted s s ∧ (j ∈ pendingKeys ∨
    j = "拒绝判定" ∧ ∃ u, s.now.lookup "outerUse" = some (.just u))

theorem no_pending {s j} (stop : j ∈ returnsTo) (pending : Pending s j) : False := by
  have disjoint : ∀ k ∈ returnsTo, k ∉ pendingKeys ∧ k ≠ "拒绝判定" := by decide
  rcases pending.2 with inside|⟨eq,_⟩
  · exact (disjoint j stop).1 inside
  · exact (disjoint j stop).2 eq

theorem step_pending {s t : State} (given : Granted s s)
    (same : t.now.lookup "activeUse" = s.now.lookup "activeUse") : Granted s t := by
  simpa only [Granted,same] using given

/-- 回到五或六阶段的下一决策点时，所有已经发动且待完成的能力必已消耗一个槽。 -/
theorem leg_debit {c first s t j k}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (path : Leg s t)
    (pc : t.pc = pcAt k) (keys : k ∈ returnsTo)
    (src : s.pc = pcAt j) (room : openRoom j = true) :
    giftSlots t ≤ giftSlots s ∧ (Pending s j → giftSlots t < giftSlots s) := by
  have subset : returnsTo ⊆ stops := by decide
  induction path generalizing j with
  | halt =>
    have eq := same_pc (src.symm.trans pc)
    exact ⟨Nat.le_refl _,fun h => False.elim (no_pending (eq.symm ▸ keys) h)⟩
  | @step s m t l _ edge next ih =>
    have raw := (reviewStep_iff.mp edge).1
    have later := Reach.extend reach raw
    have before := (Invariant.reachable_layout init reach).1
    have after := (Invariant.reachable_layout init later).1
    obtain ⟨i,atI⟩ := next.live init later pc
    have near : nearby i = true := List.any_eq_true.mpr ⟨k,keys,List.contains_iff_mem.mpr
      (path_front verified init later next atI pc (subset keys))⟩
    obtain ⟨n,env,g,out,e⟩ := transit verified init reach raw
    have key := same_pc (e.pc.symm.trans src)
    subst j
    obtain ⟨fixed,whereTo⟩ := still_step e room atI near
    have recurs : giftSlots t ≤ giftSlots m ∧ (Pending m i → giftSlots t < giftSlots m) := by
      rcases whereTo with valid|stop
      · exact ih later pc atI valid
      · rw [next.halted atI (subset stop)]
        exact ⟨Nat.le_refl _,fun h => False.elim (no_pending stop h)⟩
    obtain ⟨tree,added|⟨keep,route⟩⟩ := charged_only e room atI near
    · obtain ⟨weak,strict⟩ := reduced verified before fixed e added tree
      exact ⟨Nat.le_trans recurs.1 weak,fun h => Nat.lt_of_le_of_lt recurs.1 (strict h.1)⟩
    have uses := unchanged_uses e keep
    rw [← count_stable fixed uses tree]
    refine ⟨recurs.1,fun h => recurs.2 ?_⟩
    have move := continued verified before after fixed uses
    rcases h with ⟨gift,inFlight|⟨check,outer,seen⟩⟩
    · rcases route inFlight with ⟨inner,next⟩|⟨valid,same⟩
      · obtain ⟨fresh,outer⟩ := inner_granted verified before gift (inner ▸ e.pc) raw
        exact ⟨move fresh,.inr ⟨next,outer⟩⟩
      · exact ⟨move (step_pending gift same),.inl valid⟩
    · obtain ⟨valid,same⟩ := inner_successor verified init later e check atI seen next pc keys
      exact ⟨move (step_pending gift same),.inl valid⟩

end Rule.Friendly.Evidence.Gift
