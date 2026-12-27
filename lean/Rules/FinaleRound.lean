import Rules.FinaleReach
import Rules.Round
import Space.CostBound

namespace Rule.Finale
open Machine Space.Cost Round

/-- 完整程序的控制图来自实际节点及各守卫列出的所有出口。 -/
def roundGraph := graph program

private theorem flat_check : (roundGraph.all fun a => a.dest != .nested) = true := by
  decide +kernel

theorem round_flat : Flat roundGraph := by
  intro a mem
  exact bne_iff_ne.mp (List.all_eq_true.mp flat_check a mem)

theorem round_prefix {extra c first s}
    (h : Flow.beginGame program extra c = .ok first) (reach : Reach program first s) :
    Tape roundGraph (pcAt "首队长") s.log s.pc ∧ Plain s.pc := by
  have tape := control_prefix h reach
  exact ⟨tape,tape_plain round_flat tape⟩

/-- 完整程序跨轮回入口由“分流”继续。首队长和首次抽取的前驱不受跨轮影响。 -/
theorem round_previous {extra c first s k}
    (h : Flow.beginGame program extra c = .ok first) (reach : Reach program first s)
    (atKey : s.pc = pcAt k) :
    (k = "首队长" → s.log = []) ∧
    (k = "轮前" → Prior roundGraph k s.log [("首队长",.pick)]) ∧
    (k = "手下初区" → Prior roundGraph k s.log [("轮前",.auto),("分流",.auto)]) ∧
    (k = "字母" → Prior roundGraph k s.log [("轮前",.auto),("手下初区",.pick)]) ∧
    (k = "商议" → Prior roundGraph k s.log
      [("轮前",.auto),("手下初区",.pick),("字母",.draw),("分流",.auto)]) ∧
    (k = "复原" → Prior roundGraph k s.log [("商议",.pick),("商议",.auto)]) ∧
    (k = "轮初强制" → Prior roundGraph k s.log [("复原",.auto)]) ∧
    (k = "整组推理" → Prior roundGraph k s.log [("分流",.auto)]) ∧
    (k = "决战准备" → Prior roundGraph k s.log
      [("商议",.pick),("整组推理",.words),("分流",.auto)]) ∧
    (k = "答题" → Prior roundGraph k s.log [("决战准备",.auto),("判定",.auto)]) ∧
    (k = "判定" → Prior roundGraph k s.log [("答题",.pick)]) := by
  have tape := (round_prefix h reach).1
  rw [atKey] at tape
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro rfl
    exact first_only round_flat (by decide +kernel) tape
  all_goals
    rintro rfl
    exact previous round_flat (by decide) (by decide +kernel) tape

end Rule.Finale
