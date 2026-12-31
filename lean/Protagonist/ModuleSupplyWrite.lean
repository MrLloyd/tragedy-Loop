import Protagonist.PlotGridWrite
import Protagonist.ModulePanelCases

/-! 对普通盘面每个完整坐标分别同步。完整键只要改变，就至少有一笔增量，
    其余项须守住该坐标，键不变时使用前一份已同步的值。 -/
namespace Joint.ModuleSupport.Delta
open Joint.Plot
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

theorem fold_cell {key goal : Coord} (P : Panel → Prop)
    (apart : ∀ (s : Panel) (r : Coord), r.take key.length ≠ key → P s → P (s.write r))
    (change : ∀ s : Panel, P (s.write goal)) {rs : List Coord}
    (fixed : ∀ r ∈ rs, r.take key.length = key → r = goal)
    (s : Panel) (carry : P s ∨ goal ∈ rs) : P (rs.foldl Panel.write s) := by
  induction rs generalizing s with
  | nil => exact carry.resolve_right (by simp)
  | cons x xs ih =>
    apply ih (fun r m => fixed r (List.mem_cons_of_mem _ m))
    rcases carry with known|listed
    · left
      by_cases matchKey : x.take key.length = key
      · rw [fixed _ List.mem_cons_self matchKey];exact change _
      · exact apart s x matchKey known
    · rcases List.mem_cons.mp listed with rfl|tail
      · exact Or.inl (change _)
      · exact Or.inr tail

theorem write_cell {xs ys : Grid} {ks : List Coord}
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    {key : Coord} {tag : String} (label : key.head? = some tag)
    (plain : tag ≠ "标志") (sep : tag ≠ "=")
    (old : headed xs tag key.length) (new : headed ys tag key.length)
    (P : Panel → Prop)
    (apart : ∀ (s : Panel) (r : Coord), r.take key.length ≠ key → P s → P (s.write r))
    (change : ∀ s : Panel, P (s.write (report ys key)))
    (s : Panel) (carry : value xs key = value ys key → P s) :
    P ((changedRows xs ys ks).foldl Panel.write s) := by
  refine fold_cell (key:=key) P apart change
    (fun _ member => same_row keys label plain sep old new member) s ?_
  by_cases same : value xs key = value ys key
  · exact Or.inl (carry same)
  · right
    have r := changed_key keys same
    rw [report,canonical_head label plain] at r
    exact r

end Joint.ModuleSupport.Delta
