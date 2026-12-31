import Protagonist.ModulePublish
import Protagonist.IntervalComplete

namespace Joint.Fourth
open Rule Machine ModuleSupport.Origin
set_option maxRecDepth 15000
set_option maxHeartbeats 1600000

/-- 在每个实际可达父节点上量化原域的全部未访行，包括将被拒绝的行。
    取值、冻结、更新、下一读盘、消息与完整模式保留条件共用一次原步。 -/
theorem row_arguments {j s n l visited} (reach : GameReach j s)
    (norm : normalize Round.program s = .ok (some n)) (legal : l ∈ n.labels)
    (fresh : l ∉ visited) (h : Target) :
    ∃ t ms env mid raw old post wire,
      step Round.program s l = .ok t ∧
      FromStep s n l ms env mid raw old post wire ∧
      Action.raw s n l.values = .ok old ∧
      EffectSupport.published s n l.values = .ok ms ∧
      Interval.changes (Interval.projectAt h s) (Interval.input n) env = .ok (raw,post) ∧
      t.now = post.now ∧
      Interval.link h (Interval.projectAt h s) (Interval.input n) l.values =
        .ok (Interval.projectAt h t) ∧
      (EffectSupport.keep h s n l.values = true ↔ fits h t = true) ∧
      (l ∈ Frontier.remaining false h s n visited ↔ Interval.CanFinish h t ∨
        Interval.Unfinished h (Interval.span h (Interval.projectAt h t)) t) := by
  have live : outcome s = none := by
    unfold outcome
    split
    · rename_i eq
      simp [normalize,eq] at norm
    · rfl
  obtain ⟨ls,atRoot,_,total⟩ := (reachable_modes j s reach live).1
  simp [enabled,norm,Except.map] at atRoot
  subst ls
  obtain ⟨t,stepOK⟩ := (total l).mp legal
  obtain ⟨_,norm',_,ex⟩ := edge_iff.mp stepOK
  rw [norm] at norm'
  cases norm'
  obtain ⟨ms,sent,_⟩ := EffectSupport.delta ex
  have base := reach
  obtain ⟨root,init,path⟩ := base
  obtain ⟨env,mid,raw,old,post,wire,row⟩ :=
    ModuleSupport.Origin.from_step init path norm legal sent
  have now := congrArg State.now (row.recorded ex)
  refine ⟨t,ms,env,mid,raw,old,post,wire,stepOK,row,?_,sent,?_,now,
    Interval.link_of_execute h ex,EffectSupport.exact_effect ex,
    Frontier.complete_row reach norm legal fresh ex⟩
  · obtain ⟨xs,bind,rfl⟩ := row.values
    obtain ⟨_,w,put⟩ := row.before
    simp only [Action.raw,SlotBridge.bindOK]
    exact ⟨_,bind,_,w,_,put,_,row.read,row.decoded⟩
  · obtain ⟨_,w,put⟩ := row.before
    obtain ⟨_,w',put'⟩ := row.after
    rw [Interval.changes_eq]
    simp only [executePatch,SlotBridge.bindOK]
    exact ⟨_,w,_,put,_,row.read,_,w',_,put',rfl⟩

end Joint.Fourth
