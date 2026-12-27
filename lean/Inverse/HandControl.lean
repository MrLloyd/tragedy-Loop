import Inverse.HandPublish
import Inverse.HandDeal
import Rules.FinaleRound

/-! 从正式单步提取消息发布和下一控制点的对应。 -/
namespace Inverse.Hand
open Rule Rule.Machine Rule.Space.Cost Rule.Control

set_option maxRecDepth 21000
set_option maxHeartbeats 2100000

private theorem transition : (graph Round.program).all (fun arc =>
    (arc.source == "复原") == (arc.dest == .jump "轮初强制")) = true := by
  decide +kernel

private theorem next_control {lib snap env out pc}
    (transfer : Machine.transfer lib snap env [] out = .ok pc)
    (flat : target out ≠ .nested) :
    pc = pcAt "轮初强制" ↔ target out = .jump "轮初强制" := by
  match out with
  | .push (.unit ⟨k,[]⟩) =>
    cases transfer
    simp [target,pcAt,Block.push]
  | .endGame _ =>
    rw [Machine.transfer] at transfer
    obtain ⟨_,_,transfer⟩ := ok_bind transfer
    obtain ⟨seats,_,transfer⟩ := ok_bind transfer
    cases seats with
    | nil => contradiction
    | cons w ws => cases transfer; simp [target,pcAt]
  | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => exact False.elim (flat rfl)

private theorem after {s l t} {n : Normal} (node : n.node ∈ Round.program.nodes)
    (tail : n.tail = []) (run : execute Round.program s n l = .ok t) :
    t.pc = pcAt "轮初强制" ↔ n.node.key = "复原" := by
  obtain ⟨g,out,_,mem,transfer⟩ := exit_used run
  have arc : (⟨n.node.key,prompt n.node.offer,target out⟩ : Arc) ∈ graph Round.program :=
    List.mem_flatMap.mpr ⟨n.node,node,List.mem_map.mpr ⟨(g,out),mem,rfl⟩⟩
  rw [tail] at transfer
  rw [next_control transfer (Finale.round_flat _ arc)]
  have h := beq_iff_eq.mp (List.all_eq_true.mp transition _ arc)
  change (n.node.key == "复原") = (target out == .jump "轮初强制") at h
  rw [← beq_iff_eq,← h,beq_iff_eq]

private theorem published {s n l t} (run : execute Round.program s n l = .ok t) :
    ∃ ms snap env raw, t.log = s.log ++ [⟨l,ms,t.now,t.pc⟩] ∧
      eval Round.program.library snap env n.node.effect.messages = .ok raw ∧
      ∀ i, Received i ms ↔ Has i raw := by
  unfold execute at run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,patch,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,sent,run⟩ := ok_bind run
  obtain ⟨ms,decode,run⟩ := ok_bind run
  cases run
  unfold executePatch at patch
  obtain ⟨_,_,patch⟩ := ok_bind patch
  obtain ⟨_,_,patch⟩ := ok_bind patch
  obtain ⟨_,evaluated,patch⟩ := ok_bind patch
  obtain ⟨_,_,patch⟩ := ok_bind patch
  obtain ⟨_,_,patch⟩ := ok_bind patch
  cases patch
  exact ⟨ms,_,_,_,rfl,evaluated,fun i => (decoded decode i).trans (publish sent i)⟩

/-- 任一可达步进入轮初强制时每个席位必有本人的手牌。
    逆向只需核验尚未经过第一次复原的控制段。 -/
theorem event_step {c s v l t} (init : start c = .ok s) (prev : Reach Round.program s v)
    (edge : step Round.program v l = .ok t) :
    ∃ ms k, t.log = v.log ++ [⟨l,ms,t.now,t.pc⟩] ∧ v.pc = pcAt k ∧
      (t.pc = pcAt "轮初强制" ↔ k = "复原") ∧
      (t.pc = pcAt "轮初强制" → ∀ i ∈ ["0","1","2","J"], Received i ms) ∧
      (k ∈ beforeKeys → ∀ i, ¬ Received i ms) := by
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
  obtain ⟨f,pc,node,key,_⟩ := normalized_offer norm
  obtain ⟨ms,_,_,_,log,made,projected⟩ := published run
  rcases (Finale.round_prefix init prev).2 with ⟨k,here⟩|⟨_,_,fin⟩
  · have eq := pc.symm.trans here
    have tail : n.tail = [] := (Cursor.live.inj eq).2
    have same : f = ⟨k,[]⟩ := Work.run.inj (Cursor.live.inj eq).1
    have name : n.node.key = k := key.trans (congrArg Frame.address same)
    have restore := after node tail run
    refine ⟨ms,k,log,here,by rw [restore,name],?_,?_⟩
    · intro tick i hi
      exact (projected i).mpr (restore_has_hand node (restore.mp tick) made hi)
    · intro early i h
      exact before_no_hand node (name ▸ early) made i ((projected i).mp h)
  · rw [fin] at pc
    contradiction

end Inverse.Hand
