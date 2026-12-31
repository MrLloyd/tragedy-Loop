import Protagonist.ModuleWriteCases
import Protagonist.PlotPanel
import Protagonist.PlotSupport

/-! 用同一首三格读取证明覆盖模块事件和 FS 的时点。 -/
namespace Joint.ModuleSupport.Delta
open Rule Origin
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

structure Timed (xs : Grid) (c d : Nat) (p : String) : Prop where
  cycle : Single xs "轮" (toString c)
  day : Single xs "日" (toString d)
  phase : Single xs "阶段" p

theorem timed {snap w xs c d p} (avail : w ≠ Rule.View.past)
    (h : Display snap w xs) (ready : Time (side snap w) c d p) : Timed xs c d p := by
  obtain ⟨_,more,_,_,rfl,r⟩ := top avail h ready
  have other := Joint.Plot.panel_rest (xs := more) (w := w) r
  constructor
  all_goals
    refine ⟨by simp,?_⟩
    intro a b within head
    simp only [List.mem_cons,Prod.mk.injEq] at within
    rcases within with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|tail
    all_goals first | exact ⟨rfl,rfl⟩ | exact False.elim (other _ _ tail (by simp [head])) |
      exact False.elim ((by decide : _ ≠ _) head)

theorem single_nat {α : Type} {xs ys k old now ks}
    (keys : ∀ a, a ∈ ks ↔ a ∈ (xs ++ ys).map Prod.fst)
    (first : Single xs k (toString (old : Nat))) (last : Single ys k (toString (now : Nat)))
    (label : k ≠ "=") (plain : k ≠ "标志")
    (write : α → Coord → α) (get : α → Nat)
    (rest : ∀ p r, r.head? ≠ some k → get (write p r) = get p)
    (step : ∀ p, get (write p [k,"=",toString now]) = now)
    (p : α) (held : get p = old) :
    get ((changedRows xs ys ks).foldl write p) = now := by
  simpa only [decimal_index,Option.getD_some] using
    single_sync keys first last label plain write get (fun x => x.toNat?.getD 0)
      rest (fun p => by simp [step,decimal_index]) p (by simp [held,decimal_index])

theorem plot_other (s : Plot.Public) (r : Coord) :
    (r.head? ≠ some "轮" → (s.write r).cycle = s.cycle) ∧
      (r.head? ≠ some "日" → (s.write r).day = s.day) ∧
      (r.head? ≠ some "阶段" → (s.write r).phase = s.phase) := by
  refine cases_public s r (fun row out =>
      (row.head? ≠ some "轮" → out.cycle = s.cycle) ∧
      (row.head? ≠ some "日" → out.day = s.day) ∧
      (row.head? ≠ some "阶段" → out.phase = s.phase)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    intros
    refine ⟨?_,?_,?_⟩
    all_goals intro diff
    all_goals first | rfl | exact False.elim (diff rfl) | skip
  all_goals
    rename_i z k
    have rewrite : s.write ["实物",z,"密","=",k] =
        (if Make.boards.contains z then
          {s with amounts := (z,k.toNat?.getD 0)::(s.amounts.filter (·.1 != z))}
        else s) := rfl
    rw [rewrite]
    split <;> rfl

theorem plot_clock {xs ys c d p b e q ks}
    (keys : ∀ a, a ∈ ks ↔ a ∈ (xs ++ ys).map Prod.fst)
    (first : Timed xs c d p) (last : Timed ys b e q)
    (s : Plot.Public) (clock : s.cycle = c ∧ s.day = d ∧ s.phase = p) :
    let t := (changedRows xs ys ks).foldl Plot.Public.write s
    t.cycle = b ∧ t.day = e ∧ t.phase = q := by
  refine ⟨?_,?_,?_⟩
  · refine single_nat keys first.cycle last.cycle (by decide) (by decide)
      Plot.Public.write Plot.Public.cycle ?_ ?_ s clock.1
    · exact fun a r => (plot_other a r).1
    · intro a
      change (toString (_ : Nat)).toNat?.getD _ = _
      rw [decimal_index];rfl
  · refine single_nat keys first.day last.day (by decide) (by decide)
      Plot.Public.write Plot.Public.day ?_ ?_ s clock.2.1
    · exact fun a r => (plot_other a r).2.1
    · intro a
      change (toString (_ : Nat)).toNat?.getD _ = _
      rw [decimal_index];rfl
  · refine single_sync keys first.phase last.phase (by decide) (by decide)
      Plot.Public.write Plot.Public.phase id ?_ ?_ s clock.2.2
    · exact fun a r => (plot_other a r).2.2
    · intro a
      rfl

end Joint.ModuleSupport.Delta
