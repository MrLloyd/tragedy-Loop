import Rules.FriendlyRequestsGains

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


def stageFive := Round.optional.head (by decide)
theorem declarations : incoming "拒绝判定" = [stageFive,slot 0,slot 10] := rfl

theorem five_use {s m l n env g out a} (e : Transit s m l n env g out)
    (node : n.node = stageFive) (pc : m.pc = pcAt "拒绝判定")
    (held : m.now.lookup "activeUse" = some (.just a)) :
    eval program.library (atPoint s n.node.point) (env ++ n.env) fiveUse = .ok a := by
  have yes : g = Round.isFriend := by
    have hit : reaches "拒绝判定" (g,out) := by simp [reaches,e.jump pc]
    have found := List.mem_filter.mpr ⟨e.entry,hit⟩
    rw [node,show stageFive.effect.exits.filter (reaches "拒绝判定") =
      [(Round.isFriend,fiveJump)] by rfl,List.mem_singleton] at found
    exact (Prod.mk.inj found).1
  have prep : Phase.ready n.node := by rw [node]; decide +kernel
  have write : Agree.containsWrite n.node.effect.patch "activeUse" fiveGuard := by
    rw [node]; decide +kernel
  obtain ⟨_,stage,v,prepare,install,done,look⟩ := commit_lookup e.run e.bound (Agree.containsWrite_mem write)
  let snap := restrict program.schema n.node.point stage
  have fixed : ∀ k, k ≠ "finaleRecords" → snap.now.lookup k =
      (atPoint s n.node.point).now.lookup k := by
    intro k ne
    apply Phase.lifted
    apply (install_frame install).2.2 k
    left
    rw [writes_names (p := program) (n := n.node) (s := snapshot s)
      (env := env ++ n.env) prepare]
    intro h
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp h
    exact ne (beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp prep).1 _ mem))
  have exactFrame : agree snap (atPoint s n.node.point) :=
    fun k h => fixed k (fun eq => (by decide : "finaleRecords" ∉ inspected) (eq ▸ h))
  have guard := e.guard
  rw [yes] at guard
  have witness : eval program.library snap (env ++ n.env) Round.isFriend = .ok (.b true) := by
    simpa only [Round.isFriend,Flow.x,E.first,E.eq,txt,E.key,Casting.v,eval.eq_5,eval.eq_4,
      eval.eq_2,eval.eq_1] using guard
  change eval program.library snap (env ++ n.env) fiveGuard = .ok v at done
  rw [held] at look
  cases look
  rw [fiveGuard,Death.eval_cond witness,if_pos rfl,eval.eq_4] at done
  obtain ⟨out,selected,placed⟩ := ok_bind done
  cases placed
  have safe : safeTerm fiveUse := by decide +kernel
  rw [sameEval exactFrame (sameAll exactFrame safeHelpers) safe] at selected
  exact selected

theorem six_use {s m l n env g out a} (e : Transit s m l n env g out)
    (node : n.node = slot 0)
    (held : m.now.lookup "activeUse" = some (.just a)) :
    eval program.library (atPoint s n.node.point) (env ++ n.env) sixUse = .ok a := by
  have write : singleWrite n.node "activeUse" (E.cond isDeclaration (.un .just sixUse) absentUse) := by
    rw [node]; decide +kernel
  obtain ⟨_,ev,look⟩ := e.write write
  rw [held] at look
  cases look
  rcases Event.Bound.cond_result ev with chosen|none
  · rw [eval.eq_4] at chosen
    obtain ⟨_,issued,value⟩ := ok_bind chosen
    cases value
    exact issued
  · rw [absentUse,eval.eq_1] at none;cases none

def preserved (n : Node) := stableField n "roster" && stableField n "tokens"
theorem stable_graph :
    (incoming "拒绝判定").all preserved ∧ (incoming "友好发动").all preserved := by decide +kernel

theorem declaration_ok {s m l n env g out xs}
    (e : Transit s m l n env g out) (scope : Scope s.now)
    (pc : m.pc = pcAt "拒绝判定")
    (tokens : m.now.lookup "tokens" = some (cells xs)) :
    Gift.Valid m (Approved (Invariant.entities m.now) xs) := by
  have inside := incoming_of e pc
  obtain ⟨ro,st⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp stable_graph.1 _ inside)
  rw [declarations] at inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  have point : n.node.point ∈ [53,200,205] := by
    rcases inside with eq|eq|eq <;> rw [eq] <;> decide
  have access : ∀ pt ∈ [53,200,205],
      grant program.schema pt .now "roster" = some (.many .seq castT) ∧
      grant program.schema pt .now "loc" = some (.many .seq locT) ∧
      grant program.schema pt .now "dead" = some (.many .seq cardT) ∧
      grant program.schema pt .now "tokens" = some Stock.submitT := by decide +kernel
  obtain ⟨a,b,c,d⟩ := access _ point
  have legal := scope_at (s := s) scope a b c
  have same : (atPoint s n.node.point).now.lookup "roster" = m.now.lookup "roster" :=
    (visible_lookup a _).trans (e.unchanged ro).symm
  have actual : (atPoint s n.node.point).now.lookup "tokens" = some (cells xs) :=
    (visible_lookup d _).trans ((e.unchanged st).symm.trans tokens)
  rw [← entities_same same]
  intro u held
  rcases inside with five|six|delegate
  · exact approved_lookup legal actual (five_use e five pc held)
  · exact approved_lookup legal actual (six_use e six held)
  · have use := inner_entry e.run e.bound delegate u held
    change eval program.library (atPoint s 205) _ (declaredUse asDelegate Flow.x) = _ at use
    rw [show (205:Nat) = n.node.point by rw [delegate];rfl] at use
    exact approved_lookup legal actual use

end Rule.Ledger.Friend
