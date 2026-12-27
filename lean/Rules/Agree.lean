import Rules.AgreeAll
import Rules.AgreeEvent
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting Round

/-- 即便输入盘含重复卡，给重复出现的胆小鬼选同一首项，其他强制项取首项，
    也总有一行保留下来。该构造仅作存在性证明，生成器保留所有相容行。 -/
theorem table_total (s : Snapshot) : Positive program.library s forcedTable := by
  intro t empty
  rw [force_table,forceBody] at empty
  have input := empty
  unfold keep at input
  obtain ⟨_,_,_,src,_⟩ := flat_trace input
  obtain ⟨_,_,eq,x,mem,safe⟩ := combination_good src
  have keptHere : Has x (.many .seq t []) := by
    refine survives empty ⟨_,src,_,_,_,eq,mem⟩ ?_
    intro p
    have get : eval forceLib s [("五行",x),("累计." ++ "五行",p),("_单位",.b true)] (v "五行") =
        .ok x := by rw [v,eval.eq_2]; rfl
    obtain ⟨_,moves,good⟩ := combined safe get
    obtain ⟨_,unfolded⟩ := applied force_link moves
    rw [compatibleRow,unfolded]
    exact agrees_first good
  obtain ⟨_,_,_,e,h⟩ := keptHere
  cases e
  contradiction

theorem table_positive {c first s} (_verified : verify program = .ok ())
    (_init : Flow.beginGame program extra c = .ok first)
    (_reachable : Reach program first s) (_pc : s.pc = pcAt "五强制") :
    Positive program.library (restrict program.schema 33 (snapshot s)) forcedTable :=
  table_total _

end Rule.Agree
