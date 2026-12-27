import Rules.ProgressRevisitDeny
import Rules.ProgressAnchor
import Rules.Reachability

namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

/-- 当前标记为空则完整历史的任一同阶段投影都没有拒绝。
    以任意终点日期为参数，允许换日、跨阶段与截回。 -/
theorem unmarked {c first s}
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s)
    (clear : s.now.lookup "friendRejected" = some (.null refusalT))
    (x : Pair) (now : Row) (r : Retry.Record)
    (mem : Retry.row candidateT r ∈ Log.projected menuLib x now (atPoint s 200).past) :
    r.refused = none := by
  induction reach with
  | initial =>
    simp [Log.projected,atPoint,restrict,snapshot,(Finale.initial_control init).1] at mem
  | @extend s u l prev edge ih =>
    have before : s.now.lookup "friendRejected" = some (.null refusalT) := by
      rcases Log.marker_step edge with same|⟨_,fresh⟩
      · exact same.symm.trans clear
      · rw [clear] at fresh
        cases fresh
    obtain ⟨_,_,_,run⟩ := edge_iff.mp edge
    obtain ⟨_,_,_,added⟩ := executed_event run
    have past : (atPoint u 200).past = (atPoint s 200).past ++ [Log.pastRow u.now] := by
      simp only [atPoint,restrict,snapshot,added,List.map_append,List.map_cons,List.map_nil]
      rfl
    rw [past,Log.snoc,List.mem_append] at mem
    rcases mem with earlier|last
    · exact ih before earlier
    unfold Log.contribution at last
    split at last <;> try contradiction
    let i := (atPoint s 200).past.length
    change Retry.row candidateT r ∈ (Log.onRow menuLib x i _).toOption.toList at last
    cases value : Log.onRow menuLib x i (Log.pastRow u.now) with
    | error e => rw [value] at last; contradiction
    | ok y =>
      rw [value] at last
      cases List.mem_singleton.mp last
      rw [Log.onRow,Log.direct] at value
      obtain ⟨_,_,_,entry,endEq⟩ := Event.Bound.bin_result value
      rw [Log.event_at (i := i) (k := none) x (Or.inl clear)] at entry
      cases entry
      rcases r with ⟨_,_ | k⟩
      · rfl
      · cases endEq

end Rule.Friendly.Evidence

namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting Round Invariant
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def eligibleRow (a : Sample) (v : V) :=
  v = stopV "结束" ∨ v ∈ a.tree ∨
   ∃ x ∈ a.rows, x.1 = v ∧ ¬ Retry.excluded (a.readings x).c (a.readings x).h
      (Retry.ask (a.owner.pair x.2))

theorem full_scan {c first s}
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (pc : s.pc = pcAt "六友好") (v : V) :
    v ∈ (sample s).rowsKept ↔ eligibleRow (sample s) v := by
  rw [Sample.exact,eligibleRow]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨x,m,label,allowed⟩
    refine ⟨x,m,label,?_⟩
    intro denied
    have full := (reachable_layout init reach).1
    have row := (real_sample installed_verify full).observations x m
    refine allowed ?_ denied
    rcases denied with ⟨_,_,bad⟩ | ⟨high,k,_,r,inside,hit⟩
    · cases bad
    rcases Log.old init reach with clear|⟨_,_,_,last⟩
    · have member := List.mem_reverse.mp (List.takeWhile_subset _ inside)
      have seen := List.mem_map_of_mem (f := Retry.row candidateT) member
      rw [Log.witness_history (complete_reads full 200) row] at seen
      have none := unmarked init reach clear _ _ _ seen
      rw [none] at hit
      cases hit
    exact Gift.gate_open installed_verify full (Rule.Progress.at_six installed_verify init reach pc)
      last row high
  · rintro ⟨x,m,label,allowed⟩
    exact ⟨x,m,label,fun _ => allowed⟩

/-- 筛选条件直接写成完整后缀上的数学谓词。只有六友好与选择是否单纯升槽
    两处会缩小原始域。重放、胜者和消息沿用同一条原始边。 -/
def admitted (s : State) (n : Normal) (l : Label) : Prop :=
  if n.node.point = 200 then
    ∃ v, eligibleRow (sample s) v ∧ l = ⟨n.mode,[v]⟩
  else if n.node.point = 219 then
    ∃ c, Wizard (here s n) c ∧
      (l = ⟨n.mode,[stopV "放弃"]⟩ ∨ (l = ⟨n.mode,[stopV "加槽"]⟩ ∧ (c.wm → c.now.ex < 30)))
  else True

theorem reviewed_iff {c s n} (raw : GameReach c s)
    (norm : normalize program s = .ok (some n)) (l : Label) (t : State) :
    reviewStep program s policy l = .ok t ↔ step program s l = .ok t ∧ admitted s n l := by
  obtain ⟨first,init,reach⟩ := raw
  have full := (reachable_layout init reach).1
  have pc := Event.Evidence.pc_key init reach norm
  have use (ys) (selected : effective program s policy = .ok (some (replace n ys))) :
      reviewStep program s policy l = .ok t ↔
        step program s l = .ok t ∧ ∃ x ∈ ys, l = ⟨n.mode,[x]⟩ := by
    rw [reviewStep_iff]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨m,val,mem⟩
      rw [selected] at val
      cases val
      rw [menu_labels] at mem
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
      exact ⟨x,h,rfl⟩
    · rintro ⟨x,h,rfl⟩
      exact ⟨_,selected,by rw [menu_labels]; exact List.mem_map.mpr ⟨_,h,rfl⟩⟩
  unfold admitted
  by_cases six : n.node.point = 200
  · have only : program.nodes.filter (·.point == 200) = [slot 0] := rfl
    obtain ⟨_,_,m,_⟩ := normalized_offer norm
    have node : n.node = slot 0 := List.mem_singleton.mp
      (only ▸ (List.mem_filter.mpr ⟨m,show (n.node.point == 200) = true by simp [six]⟩))
    rw [node] at pc
    rw [if_pos six,use _ (actual_filter installed_verify full norm six).2]
    simp only [full_scan init reach pc]
  rw [if_neg six]
  by_cases rise : n.node.point = 219
  · obtain ⟨a,w,_,selected⟩ := actual_wizard installed_verify full norm rise
    rw [if_pos rise,use _ selected]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨v,m,rfl⟩
      refine ⟨a,w,?_⟩
      rcases (wizard_both a v).mp m with rfl|⟨rfl,high⟩
      · exact .inl rfl
      · exact .inr ⟨rfl,high⟩
    · rintro ⟨d,other,rfl|⟨rfl,high⟩⟩
      · exact ⟨_,(wizard_both _ _).mpr (.inl rfl),rfl⟩
      have wm := V.b.inj (Except.ok.inj (w.wm.symm.trans other.wm))
      have value := V.n.inj (Except.ok.inj (w.slot.symm.trans other.slot))
      exact ⟨_,(wizard_both _ _).mpr (.inr ⟨rfl,by rwa [wm,value]⟩),rfl⟩
  rw [if_neg rise,and_true,unchanged_edges six rise norm]

end Rule.Friendly.Evidence
