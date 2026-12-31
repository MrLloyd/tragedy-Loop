import Protagonist.ModulePanelCases
import Protagonist.ModulePlotTime

/-! F4 的三项时点读回至模块盘面。 -/
namespace Joint.ModuleSupport.Delta
open Rule Origin
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

theorem panel_other (s : Panel) (r : Coord) :
    (r.head? ≠ some "轮" → (s.write r).cycle = s.cycle) ∧
      (r.head? ≠ some "日" → (s.write r).day = s.day) ∧
      (r.head? ≠ some "阶段" → (s.write r).phase = s.phase) := by
  refine cases_panel s r (fun row out =>
      (row.head? ≠ some "轮" → out.cycle = s.cycle) ∧
      (row.head? ≠ some "日" → out.day = s.day) ∧
      (row.head? ≠ some "阶段" → out.phase = s.phase)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    intros
    refine ⟨?_,?_,?_⟩
    all_goals intro diff
    all_goals first | rfl | exact False.elim (diff rfl) | skip
  all_goals
    rename_i x ts
    cases ts with
    | nil => rfl
    | cons _ ys =>
      cases ys with
      | nil => rfl
      | cons _ zs => cases zs <;> rfl

theorem panel_clock {xs ys c d p b e q ks}
    (keys : ∀ a, a ∈ ks ↔ a ∈ (xs ++ ys).map Prod.fst)
    (first : Timed xs c d p) (last : Timed ys b e q)
    (s : Panel) (clock : s.cycle = c ∧ s.day = d ∧ s.phase = p) :
    let t := (changedRows xs ys ks).foldl Panel.write s
    t.cycle = b ∧ t.day = e ∧ t.phase = q := by
  refine ⟨?_,?_,?_⟩
  · refine single_nat keys first.cycle last.cycle (by decide) (by decide)
      Panel.write Panel.cycle ?_ ?_ s clock.1
    · exact fun a r => (panel_other a r).1
    · intro a
      change (toString (_ : Nat)).toNat?.getD _ = _
      rw [decimal_index];rfl
  · refine single_nat keys first.day last.day (by decide) (by decide)
      Panel.write Panel.day ?_ ?_ s clock.2.1
    · exact fun a r => (panel_other a r).2.1
    · intro a
      change (toString (_ : Nat)).toNat?.getD _ = _
      rw [decimal_index];rfl
  · refine single_sync keys first.phase last.phase (by decide) (by decide)
      Panel.write Panel.phase id ?_ ?_ s clock.2.2
    · exact fun a r => (panel_other a r).2.2
    · intro a
      rfl

end Joint.ModuleSupport.Delta
