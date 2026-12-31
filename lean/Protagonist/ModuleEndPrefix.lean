import Protagonist.ModuleEndOnset
import Protagonist.ModulePlacedPrefix

/-! 同轮且较早的揭示、失败、主死公告恰为进入轮末后的原史前缀。
    切片根据同一次换相盘的索引，排除本次提交及以后的消息。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace HistoryAt
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}


theorem notices_stable : Round.program.nodes.all fun n =>
    !recordedAt n || stableField n "phase" := by decide +kernel

theorem at_entry (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (safe : Intact root) (arr : Arrived root t a e u)
    (other : q.header.m ≠ "FS") (eq : a = vis.seat) (kind : b.kind ∈ ["揭示","失败","主人公死亡"]) :
    (b ∈ (observed t q vis).notifications ∧ b.index < e.start.index) ↔
      b ∈ records {} 0 (visible u a) := by
  subst a
  obtain ⟨post,change,s,front,back,reach,hop⟩ := arr
  have inside : e.start ∈ front ++ e.start :: back := by simp
  have diff := hop.distinct init reach safe inside change
  obtain ⟨n,l,ms,norm,lab,ran,sent,shape⟩ := hop.ran
  have step : ActualStep s u n l ms := ⟨norm,lab,ran,sent⟩
  have missing : b ∉ slice s vis.seat ms := by
    intro hit
    obtain ⟨_,_,_,leg⟩ := step.transit init reach
    have ok := List.all_eq_true.mp notices_stable _ leg.mem
    have recd := noted init reach step hit (by
      simp only [studied,List.mem_cons,List.not_mem_nil,or_false] at kind ⊢
      rcases kind with h|h|h <;> simp [h])
    change (!recordedAt n.node || stableField n.node "phase") = true at ok
    rw [recd,Bool.not_true,Bool.false_or] at ok
    exact diff (leg.unchanged ok)
  rw [shape] at inside
  have atEnd : e.start ∈ records {} 0 (visible u vis.seat) :=
    step.rows vis.seat ▸ List.mem_append_right _ inside
  have top := (index_range atEnd).2
  rw [Nat.zero_add] at top
  have raw : (observed t q vis).notifications =
      (records {} 0 (visible t vis.seat)).filter relevant := by simp [observed,other,extract]
  rw [raw]
  constructor
  · rintro ⟨mem,earlier⟩
    exact (records_before post vis.seat (Nat.lt_trans earlier top)).mp (List.mem_filter.mp mem).1
  · intro mem
    have left := (index_range mem).2
    rw [Nat.zero_add] at left
    refine ⟨List.mem_filter.mpr ⟨(records_before post vis.seat left).mpr mem,?_⟩,?_⟩
    · simp only [studied,List.mem_cons,List.not_mem_nil,or_false] at kind
      rcases kind with h|h|h
      all_goals rw [relevant,h];rfl
    · rw [step.rows] at mem
      have old := (index_range ((List.mem_append.mp mem).resolve_right missing)).2
      rw [Nat.zero_add] at old
      exact Nat.lt_of_lt_of_le old (index_range inside).1

theorem prior_iff (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (arr : Arrived root t vis.seat e u) (other : q.header.m ≠ "FS")
    (key : k ∈ ["揭示","失败","主人公死亡"]) :
    b ∈ (observed t q vis).prior e k ↔
      b ∈ records {} 0 (visible u vis.seat) ∧ b.kind = k ∧ b.prior.cycle = loopN u := by
  simp only [Context.prior,List.mem_filter,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,h.cycle dec init]
  by_cases eq : b.kind = k
  · have tag : b.kind ∈ ["揭示","失败","主人公死亡"] := eq.symm ▸ key
    simp only [eq,true_and,← and_assoc]
    exact and_congr (at_entry init.1 (intact_origin dec init) arr other rfl tag) Iff.rfl
  · simp [eq]

end HistoryAt

end Joint.ModuleSupport.Delta
