import Rules.ProgressRevisitReply

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000


open Rule.Progress (openRoom returnsTo SameReading still_step)

/-- 回到第五或第六阶段的下一决策点之前，内调和后处理不会增加可用限次。 -/
theorem leg_debit {c first s t j k}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (path : Leg s t)
    (pc : t.pc = pcAt k) (keys : k ∈ returnsTo)
    (src : s.pc = pcAt j) (room : openRoom j = true) :
    giftSlots t ≤ giftSlots s := by
  have subset : returnsTo ⊆ stops := by decide
  induction path generalizing j with
  | halt => exact Nat.le_refl _
  | @step s m t l _ edge next ih =>
    have raw := (reviewStep_iff.mp edge).1
    have later := Reach.extend reach raw
    have before := (Invariant.reachable_layout init reach).1
    obtain ⟨i,atI⟩ := next.live init later pc
    have near : nearby i = true := List.any_eq_true.mpr ⟨k,keys,List.contains_iff_mem.mpr
      (path_front verified init later next atI pc (subset keys))⟩
    obtain ⟨n,env,g,out,e⟩ := transit verified init reach raw
    have key := same_pc (e.pc.symm.trans src)
    subst j
    obtain ⟨fixed,whereTo⟩ := still_step e room atI near
    have recurs : giftSlots t ≤ giftSlots m := by
      rcases whereTo with valid|stop
      · exact ih later pc atI valid
      · simp only [next.halted atI (subset stop),Nat.le_refl]
    obtain ⟨tree,action⟩ := charged_only e room atI near
    have stable : m.now.lookup "friendUses" = s.now.lookup "friendUses" ∨ Added s m (env ++ n.env) := by
      rcases action with reply|steady
      · obtain ⟨_,shape⟩ := reply_node e.mem reply
        exact (response_uses e shape).imp And.right And.right
      · exact .inl steady
    rcases stable with uses|add
    · rwa [← count_stable fixed uses tree]
    · exact Nat.le_trans recurs (reduced verified before fixed add tree).1

end Rule.Friendly.Evidence.Gift
