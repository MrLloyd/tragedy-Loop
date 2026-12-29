import Rules.ProgressRevisitDeny

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000


def sameColumns := menuFields ++ Log.stableFields
def Keep (s t : State) := ∀ k ∈ sameColumns, s.now.lookup k = t.now.lookup k

def denialKeys := ["六友好","拒绝判定","任意步尾"]
def checkDenial (n : Node) :=
  !denialKeys.contains n.key ||
    (sameColumns.all (fun k => k == "phase" || (n.key == "拒绝判定" && k == "friendUses") || stableField n k) &&
      (n.key == "拒绝判定" || (stableField n "meter" && stableField n "friendRejected")) &&
      (n.key == "六友好" || stableField n "friendTree"))
theorem denial_graph : program.nodes.all checkDenial := by decide +kernel

theorem stable_denial {s t l n env g out k} (e : Transit s t l n env g out)
    (pc : s.pc = pcAt k) (atKey : k ∈ denialKeys)
    (phase : s.now.lookup "phase" = t.now.lookup "phase")
    (kept : k = "拒绝判定" → s.now.lookup "friendUses" = t.now.lookup "friendUses") :
    Keep s t ∧ (k ≠ "拒绝判定" →
      s.now.lookup "meter" = t.now.lookup "meter" ∧
      s.now.lookup "friendRejected" = t.now.lookup "friendRejected") ∧
      (k ≠ "六友好" → s.now.lookup "friendTree" = t.now.lookup "friendTree") := by
  have known := List.all_eq_true.mp denial_graph _ e.mem
  simp only [checkDenial,same_pc (e.pc.symm.trans pc),List.contains_iff_mem.mpr atKey,
    Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at known
  refine ⟨?_,fun ne => ?_,fun ne => (e.unchanged (known.2.resolve_left ne)).symm⟩
  · intro j hit
    have read := List.all_eq_true.mp known.1.1 _ hit
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,same_pc (e.pc.symm.trans pc)] at read
    rcases read with (rfl|⟨eq,rfl⟩)|held
    · exact phase
    · exact kept eq
    · exact (e.unchanged held).symm
  · obtain ⟨a,b⟩ := known.1.2.resolve_left ne
    exact ⟨(e.unchanged a).symm,(e.unchanged b).symm⟩

theorem Keep.logs {s t} (keep : Keep s t) : Log.Stable t.now s.now :=
  fun k h => (keep k (List.mem_append_right _ h)).symm

theorem Keep.menu {s t} (keep : Keep s t) : ∀ k ∈ menuFields, s.now.lookup k = t.now.lookup k :=
  fun k h => keep k (List.mem_append_left _ h)

def nextTree := (f "friendTree").cat (Flow.grantOne treeKey)
def decideTree := E.cond isTree nextTree (f "friendTree")
theorem tree_write {s m l n env g out} (e : Transit s m l n env g out)
    (pc : s.pc = pcAt "六友好") :
    ∃ v, eval program.library (atPoint s 200) (env ++ n.env) decideTree = .ok v ∧
      m.now.lookup "friendTree" = some v := by
  have node : n.node = slot 0 := by_key e.mem (same_pc (e.pc.symm.trans pc)) rfl
  have write : Rule.Progress.singleWrite n.node "friendTree" decideTree := by rw [node]; decide +kernel
  obtain ⟨v,ev,look⟩ := e.write write
  rw [show n.node.point = 200 by rw [node];rfl] at ev
  exact ⟨v,ev,look⟩

theorem not_tree {s m l n env g out} (e : Transit s m l n env g out)
    (pc : s.pc = pcAt "六友好") (mid : m.pc = pcAt "拒绝判定") :
    m.now.lookup "friendTree" = s.now.lookup "friendTree" := by
  have node : n.node = slot 0 := by_key e.mem (same_pc (e.pc.symm.trans pc)) rfl
  have hit : reaches "拒绝判定" (g,out) := by simp only [reaches,e.jump mid];rfl
  have selected := e.guard
  rw [last_guard (node ▸ e.entry) hit,show n.node.point = 200 by rw [node];rfl] at selected
  have noTree := unnot (and_yes (and_yes selected).2).1
  change eval program.library (atPoint s 200) (env ++ n.env) isTree = .ok (.b false) at noTree
  obtain ⟨v,ev,look⟩ := tree_write e pc
  have read : grant program.schema 200 .now "friendTree" = some (seqT (.pair .nat .nat)) := by decide +kernel
  rw [decideTree,Death.eval_cond noTree,if_neg (by decide),f,eval.eq_3,readAt] at ev
  exact look.trans ((need_hit ev).symm.trans (visible_lookup read _))

theorem same_rank_head {s t} (keep : Keep s t)
    (tree : s.now.lookup "friendTree" = t.now.lookup "friendTree") : giftSlots s = giftSlots t := by
  have same : available s.now = available t.now := by
    funext x
    simp only [available,stampOf,fieldAt,Invariant.items,keep.menu "phase" (by decide),
      keep.menu "loop" (by decide),keep.menu "day" (by decide),keep.menu "friendUses" (by decide)]
  simp only [giftSlots,treeSlots,dayAt,fieldAt,openSlots,same,Invariant.items,tree,
    keep.menu "phase" (by decide),keep.menu "loop" (by decide),keep.menu "day" (by decide),
    keep.menu "friendUses" (by decide)]

theorem refusal_drop {c first s m d t l r z}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (src : s.pc = pcAt "六友好")
    (edge : reviewStep program s policy l = .ok m) (mid : m.pc = pcAt "拒绝判定")
    (path : Leg m t) (dest : t.pc = pcAt "六友好")
    (denied : step program m r = .ok d) (tail : d.pc = pcAt "任意步尾")
    (refused : Rejected m d) (finish : step program d z = .ok t) :
    Lifetime.Earlier (giftRank t) (giftRank s) := by
  have raw := (reviewStep_iff.mp edge).1
  have rm := Reach.extend reach raw
  have rd := Reach.extend rm denied
  have rt := Reach.extend rd finish
  have a := Rule.Progress.at_six verified init reach src
  have b := Rule.Progress.at_six verified init rt dest
  have m6 := (Rule.Progress.leg_fixed verified init rm path dest (by decide) mid (by decide)
    "phase" (by decide)).symm.trans b
  obtain ⟨_,_,_,_,e1⟩ := transit verified init reach raw
  obtain ⟨_,_,_,_,e2⟩ := transit verified init rm denied
  obtain ⟨_,_,_,_,e3⟩ := transit verified init rd finish
  have d6 := (e2.unchanged (k := "phase") (by
    obtain ⟨r,_,pre,patch,_,_⟩ := reply_node e2.mem (same_pc (e2.pc.symm.trans mid))
    rw [stableField,pre,patch]; rfl)).trans m6
  obtain ⟨one,first,_⟩ := stable_denial e1 src (by decide) (a.trans m6.symm)
    (fun h => False.elim ((by decide : "六友好" ≠ "拒绝判定") h))
  obtain ⟨two,_,tree2⟩ := stable_denial e2 mid (by decide) (m6.trans d6.symm) (fun _ => refused.uses.symm)
  obtain ⟨three,last,tree3⟩ := stable_denial e3 tail (by decide) (d6.trans b.symm)
    (fun h => False.elim ((by decide : "任意步尾" ≠ "拒绝判定") h))
  have all : Keep s t := fun k h => (one _ h).trans ((two _ h).trans (three _ h))
  have slots := same_rank_head all ((not_tree e1 src mid).symm.trans ((tree2 (by decide)).trans (tree3 (by decide))))
  obtain ⟨u,v⟩ := first (by decide)
  obtain ⟨w,y⟩ := last (by decide)
  have before := (Invariant.reachable_layout init reach).1
  have after := (Invariant.reachable_layout init rt).1
  have paid : Changed s t := by
    rw [Changed,one.menu "m" (by decide),u,← w]
    exact refusal_paid refused (Meter.reachable_meter init rm) (Invariant.reachable_layout init rm).1
  obtain ⟨owner,rows⟩ := reoffer verified before after paid all.menu
  obtain ⟨x,seen,allow,held⟩ := declaration verified before src edge mid
  have source := real_sample verified before
  have result := real_sample verified after
  have stored := marked source m6 (one.menu "leader" (by decide)).symm held refused
  have triple : Log.Three s m d t ((sample s).key x) :=
    ⟨⟨_,raw⟩,⟨_,denied⟩,⟨_,finish⟩,one.logs,two.logs,three.logs,Log.old_marker (Log.old init reach)
      v.symm,stored,Log.old_marker (Log.old init rd) y.symm,u.symm,w⟩
  have actual : Denial (sample s) (sample t) x := by
    refine ⟨⟨_,source⟩,⟨_,result⟩,seen,allow,owner,rows,?_⟩
    intro q h
    have left := source.observations q h
    have right := result.observations q (by rwa [rows])
    have level := changed_read paid all.menu left right
    exact Log.registered triple left right (complete_reads before 200) (complete_reads after 200)
      level.1 level.2 (gate_open verified after b (y.symm.trans stored) right)
  rw [giftRank,giftRank,a,b,slots,if_pos rfl,if_pos rfl]
  exact actual.decrease _

end Rule.Friendly.Evidence.Gift
