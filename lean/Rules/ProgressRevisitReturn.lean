import Rules.ProgressRevisitTree

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000


open Rule.Progress (returnsTo SameReading leg_fixed at_five at_six openRoom)

def startShape (n : Node) :=
  !returnsTo.contains n.key ||
    (["loop","day","leader","friendUses"].all (stableField n) &&
      (n.key == "六友好" || (stableField n "friendTree" &&
        n.effect.exits.all fun e => !reaches "御神木提交" e)))

theorem start_graph : program.nodes.all startShape := by decide +kernel

theorem stable_start {s m k l n env g out}
    (e : Transit s m l n env g out) (src : s.pc = pcAt k) (keys : k ∈ returnsTo)
    (phase : m.now.lookup "phase" = s.now.lookup "phase") :
    SameReading s m ∧ m.now.lookup "friendUses" = s.now.lookup "friendUses" ∧
      (m.pc = pcAt "御神木提交" → k = "六友好") ∧
      (m.pc = pcAt "拒绝判定" → m.now.lookup "friendTree" = s.now.lookup "friendTree") := by
  have shape := List.all_eq_true.mp start_graph _ e.mem
  simp only [startShape,same_pc (e.pc.symm.trans src),List.contains_iff_mem.mpr keys,
    Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at shape
  have lock : ∀ f ∈ ["loop","day","leader","friendUses"], m.now.lookup f = s.now.lookup f :=
    fun _ h => e.unchanged (List.all_eq_true.mp shape.1 _ h)
  refine ⟨?_,lock _ (by decide),?_,?_⟩
  · intro j used
    rcases List.mem_cons.mp used with rfl|mem
    · exact phase
    · exact lock _ ((by decide : ["loop","day","leader"] ⊆ ["loop","day","leader","friendUses"]) mem)
  · intro mid
    rcases shape.2 with eq|⟨_,all⟩
    · exact eq
    have no := List.all_eq_true.mp all _ e.entry
    simp only [reaches,e.jump mid] at no
    cases no
  · intro mid
    rcases shape.2 with rfl|⟨unchanged,_⟩
    · exact not_tree e src mid
    · exact e.unchanged unchanged

theorem starts_lower {s t} (lower : giftSlots t < giftSlots s) :
    Lifetime.Earlier (giftRank t) (giftRank s) := by
  unfold giftRank
  split <;> split <;> exact Prod.Lex.left _ _ lower

theorem launch_drop {c first s m d t l k}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (rm : Reach program first m)
    (given : Granted s m) (same : SameReading s m)
    (uses : m.now.lookup "friendUses" = s.now.lookup "friendUses")
    (tree : m.now.lookup "friendTree" = s.now.lookup "friendTree")
    (mid : m.pc = pcAt "拒绝判定") (edge : step program m l = .ok d)
    (started : d.pc = pcAt "友好发动") (path : Leg d t)
    (dest : t.pc = pcAt k) (keys : k ∈ returnsTo) :
    Lifetime.Earlier (giftRank t) (giftRank s) := by
  have rd := Reach.extend rm edge
  have ready := continued verified (Invariant.reachable_layout init reach).1
    (Invariant.reachable_layout init rm).1 same uses given
  obtain ⟨n,env,_,_,e⟩ := transit verified init rm edge
  have valid : openRoom _ := (same_pc (e.pc.symm.trans mid)).symm ▸
    (by decide : openRoom "拒绝判定")
  have near : nearby "友好发动" := by decide
  have fixed := (Rule.Progress.still_step e valid started near).1
  obtain ⟨tree',_⟩ := charged_only e valid started near
  obtain ⟨r,shape⟩ := reply_node e.mem (same_pc (e.pc.symm.trans mid))
  have choice := e.entry
  rw [shape.2.2.2.1,Flow.fork] at choice
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
  have add : Added m d (env ++ n.env) := by
    rcases choice with a|b
    · cases a
      have no : eval program.library (atPoint m n.node.point) (env ++ n.env) r = .ok (.b false) :=
        unnot (and_yes e.guard).1
      rcases response_uses e shape with ⟨yes,_⟩|⟨_,added⟩
      · rw [no] at yes; cases yes
      · exact added
    · cases b
      have wrong := same_pc ((e.link (k := "任意步尾") rfl).symm.trans started)
      exact False.elim ((by decide : "任意步尾" ≠ "友好发动") wrong)
  have strict := (reduced verified (Invariant.reachable_layout init rm).1 fixed add tree').2 ready
  apply starts_lower
  rw [← count_stable same uses tree]
  exact Nat.lt_of_le_of_lt (leg_debit verified init rd path dest keys started (by decide)) strict

theorem gift_drop {c first s m t l k j}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (src : s.pc = pcAt k) (keys : k ∈ returnsTo)
    (edge : reviewStep program s policy l = .ok m)
    (mid : m.pc = pcAt j) (ways : j = "拒绝判定" ∨ j = "御神木提交")
    (path : Leg m t) (dest : t.pc = pcAt k) :
    Lifetime.Earlier (giftRank t) (giftRank s) := by
  have raw := (reviewStep_iff.mp edge).1
  have rm := Reach.extend reach raw
  have rt := path.reachable rm
  have room : openRoom j := by rcases ways with rfl|rfl <;> decide
  have phase := (leg_fixed verified init rm path dest keys mid room "phase" (by decide)).symm
  have same : t.now.lookup "phase" = s.now.lookup "phase" := by
    rcases List.mem_cons.mp keys with rfl|last
    · exact (at_five verified init rt dest).trans (at_five verified init reach src).symm
    · cases List.mem_singleton.mp last
      exact (at_six verified init rt dest).trans (at_six verified init reach src).symm
  have full := (Invariant.reachable_layout init reach).1
  obtain ⟨_,_,_,_,e⟩ := transit verified init reach raw
  obtain ⟨fixed,uses,onlySix,sameTree⟩ := stable_start e src keys (phase.trans same)
  rcases ways with rfl|rfl
  · rcases reply_branches verified init rm mid path dest keys with
      ⟨_,_,accept,start,rest,_⟩|⟨_,_,denied,tail,rejected,_,last⟩
    · refine launch_drop verified init reach rm ?_ fixed uses (sameTree mid) mid accept start rest dest keys
      rcases List.mem_cons.mp keys with rfl|last
      · exact five_granted verified full (at_five verified init reach src) src raw mid
      · cases List.mem_singleton.mp last
        exact six_granted verified full (at_six verified init reach src) src edge mid
    · rcases List.mem_cons.mp keys with rfl|final
      · exact False.elim (rejected.phase (phase.trans (at_five verified init rt dest)))
      · cases List.mem_singleton.mp final
        exact refusal_drop verified init reach src edge mid path dest denied tail rejected last
  · cases onlySix mid
    have strict := tree_debit verified full src e edge mid fixed
    have avail : available m.now = available s.now := by
      funext x
      simp only [available,(stage_same fixed).1,Invariant.items,uses]
    apply starts_lower
    apply Nat.lt_of_le_of_lt (leg_debit verified init rm path dest keys mid room)
    rw [giftSlots,giftSlots,openSlots,openSlots,avail]
    exact Nat.add_lt_add_right strict _

end Rule.Friendly.Evidence.Gift
