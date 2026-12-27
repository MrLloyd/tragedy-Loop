import Rules.Flow
import Space.CostTrace

namespace Rule.Finale
open Machine Space.Cost

/-- 从真实初态构造抽取控制分量，不对制作、初始化行、程序做进一步筛选。 -/
theorem initial_control {p extra c s} (h : Flow.beginGame p extra c = .ok s) :
    s.log = [] ∧ s.pc = pcAt "首队长" := by
  unfold Flow.beginGame at h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  cases h
  exact ⟨rfl,rfl⟩

/-- 逐真实边归纳，不要求下一个选择或求值成功。 -/
theorem control_prefix {p extra c first s} (h : Flow.beginGame p extra c = .ok first)
    (reach : Reach p first s) : Tape (graph p) (pcAt "首队长") s.log s.pc := by
  obtain ⟨empty,pc⟩ := initial_control h
  simpa only [pc] using reach_tape empty reach

def launch : List Arc :=
  [⟨"首队长",.pick,.jump "轮前"⟩,
   ⟨"轮前",.auto,.jump "手下初区"⟩, ⟨"轮前",.auto,.jump "字母"⟩, ⟨"轮前",.auto,.jump "商议"⟩,
   ⟨"手下初区",.pick,.jump "字母"⟩, ⟨"手下初区",.pick,.jump "商议"⟩,
   ⟨"字母",.draw,.jump "商议"⟩, ⟨"商议",.pick,.jump "决战准备"⟩, ⟨"商议",.pick,.jump "复原"⟩,
   ⟨"商议",.auto,.jump "复原"⟩, ⟨"复原",.auto,.jump "轮初强制"⟩,
   ⟨"决战准备",.auto,.jump "答题"⟩, ⟨"决战准备",.auto,.done⟩, ⟨"答题",.pick,.jump "判定"⟩,
   ⟨"判定",.auto,.jump "答题"⟩, ⟨"判定",.auto,.done⟩,
   ⟨"整组推理",.words,.jump "决战准备"⟩, ⟨"整组推理",.words,.done⟩]

def sectionGraph (nodes : List Node) := graph ⟨[],[],nodes,.b true⟩

/-- 扩展的行、读写权、库和新增节点任意。控制分量与真实装配逐构造相等。 -/
theorem assembled (nodes more row access) :
    graph (Flow.assemble nodes more row access) = launch ++ sectionGraph nodes := rfl

theorem launch_flat : Flat launch := by
  unfold Flat
  decide

theorem base_prefix {more row access extra c first s}
    (h : Flow.beginGame (Flow.assemble [] more row access) extra c = .ok first)
    (reach : Reach (Flow.assemble [] more row access) first s) :
    Tape launch (pcAt "首队长") s.log s.pc ∧ Plain s.pc := by
  have tape : Tape launch (pcAt "首队长") s.log s.pc := control_prefix h reach
  exact ⟨tape,tape_plain launch_flat tape⟩

def Prior (arcs : List Arc) (k : String) (log : List Event) (pred : List (String × Prompt)) :=
  ∃ xs ev b m, log = xs ++ [ev] ∧ ev.next = pcAt k ∧ Tape arcs (pcAt "首队长") xs (pcAt b) ∧
    (b,m) ∈ pred ∧ m.fits ev.label

theorem first_only {arcs log} (flat : Flat arcs) (unique : sources arcs "首队长" = [])
    (tape : Tape arcs (pcAt "首队长") log (pcAt "首队长")) : log = [] := by
  rcases tape_incoming flat tape with ⟨_,e⟩|⟨_,_,_,_,_,_,_,mem,_⟩
  · exact e
  · simp [unique] at mem

theorem previous {arcs log k pred} (flat : Flat arcs) (key : k ≠ "首队长")
    (lookup : sources arcs k = pred) (tape : Tape arcs (pcAt "首队长") log (pcAt k)) :
    Prior arcs k log pred := by
  subst pred
  exact (tape_incoming flat tape).resolve_left (fun e => key e.1)

/-- 实际前驱、标签类别和前一份完整前缀同时存在。 -/
theorem launch_previous {log k} (tape : Tape launch (pcAt "首队长") log (pcAt k)) :
    (k = "首队长" → log = []) ∧
    (k = "轮前" → Prior launch k log [("首队长",.pick)]) ∧
    (k = "手下初区" → Prior launch k log [("轮前",.auto)]) ∧
    (k = "字母" → Prior launch k log [("轮前",.auto),("手下初区",.pick)]) ∧
    (k = "商议" → Prior launch k log [("轮前",.auto),("手下初区",.pick),("字母",.draw)]) ∧
    (k = "复原" → Prior launch k log [("商议",.pick),("商议",.auto)]) ∧
    (k = "轮初强制" → Prior launch k log [("复原",.auto)]) ∧
    (k = "决战准备" → Prior launch k log [("商议",.pick),("整组推理",.words)]) ∧
    (k = "答题" → Prior launch k log [("决战准备",.auto),("判定",.auto)]) ∧
    (k = "判定" → Prior launch k log [("答题",.pick)]) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro rfl
    exact first_only launch_flat rfl tape
  all_goals
    rintro rfl
    exact previous launch_flat (by decide) rfl tape

end Rule.Finale
