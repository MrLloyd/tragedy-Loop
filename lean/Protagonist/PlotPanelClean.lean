import Protagonist.PlotPanelFields
import Protagonist.ModuleCleanEval

/-! 已授权的两侧原盘经正式表达式生成后，表内的分号只能来自各格之间的序列化。 -/
namespace Joint.ModuleSupport.Delta
open Rule
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

theorem display_clean {p w xs} (avail : w ≠ Rule.View.past) (h : Display p w xs)
    (n : Protected p.now) (f : Protected p.frozen) : Clean xs := by
  obtain ⟨lib,run⟩ := h
  apply protected_table
  exact check_eval (call:=fun _ => false) (field:=publicField) (select:=fun _ => true)
    (by cases w <;> first | contradiction | decide +kernel) (fun _ _ => rfl) (protected_read n f)
    (fun _ _ _ bad => False.elim (Bool.false_ne_true bad)) protected_unit run

end Joint.ModuleSupport.Delta
