import Finite.StockCell

namespace Rule.Ledger
open Casting Deal Death Space.Safety
set_option maxRecDepth 10000
set_option maxHeartbeats 550000

structure Pool where
  old : List Count
  minus : List Count
  plus : List Count

def Pool.proposed (b : Pool) (a : Cell) := net a b.old b.minus b.plus
def Pool.visible (b : Pool) (a : Cell) :=
  if a.1 ∈ boardNames then if a.2 = "密" then min (b.proposed a) 3 else 0 else b.proposed a
def Pool.atCell (b : Pool) (a : Cell) :=
  if 0 < b.visible a then [(a,b.visible a)] else []
def Pool.post (b : Pool) (xs : List Cell) := xs.flatMap b.atCell
def Pool.affected (b : Pool) := (b.old ++ b.plus).map Prod.fst

structure Reads (s : Snapshot) (b : Pool) : Prop where
  old : s.now.lookup "tokens" = some (cells b.old)
  minus : s.now.lookup "removes" = some (cells b.minus)
  plus : s.now.lookup "adds" = some (cells b.plus)

def combined :=
  let q := v "格"
  E.bin .add (sub (Stock.total (f "tokens") q) (Stock.total (f "removes") q))
    (Stock.total (f "adds") q)
def limited :=
  let q := v "格"
  E.cond (allBoards.has q.first)
    (.cond (q.second.eq (token "密")) (.cond (lt (.n 3) combined) (.n 3) combined) (.n 0)) combined
def checkedRow :=
  E.bind "实际" limited (.cond (lt (.n 0) (v "实际"))
    (.one .seq ((v "格").pair (v "实际"))) (.empty .seq countT))

theorem sum_exact {s b} (seen : Reads s b) (lib : Library) (env : Row) (a : Cell) :
    eval lib s (("格",code a)::env) combined = .ok (.n (b.proposed a)) := by
  have stableKey : stable lib s (("格",code a)::env) (v "格") a := by
    intro x n
    rw [v,eval.eq_2];rfl
  have debit : eval lib s (("格",code a)::env)
      (sub (Stock.total (f "tokens") (v "格")) (Stock.total (f "removes") (v "格"))) =
      .ok (.n (measure a b.old - measure a b.minus)) :=
    eval_at_bin .sub (total_exact (Deal.Evidence.field_now seen.old) stableKey)
      (total_exact (Deal.Evidence.field_now seen.minus) stableKey)
  exact eval_at_bin .add debit (total_exact (Deal.Evidence.field_now seen.plus) stableKey)

theorem on_board (a : String) :
    (boardValues.contains (.key "位置" a)) = decide (a ∈ boardNames) := by
  apply Bool.eq_iff_iff.mpr
  simp [boardValues]

theorem limited_exact {s b} (seen : Reads s b) (lib : Library) (env : Row) (a : Cell) :
    eval lib s (("格",code a)::env) limited = .ok (.n (b.visible a)) := by
  have board : eval lib s (("格",code a)::env) (allBoards.has (v "格").first) =
      .ok (.b (decide (a.1 ∈ boardNames))) := by
    rw [← on_board]
    simp only [allBoards,klist,E.has,E.first,v,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1]
    rfl
  have plot : eval lib s (("格",code a)::env) ((v "格").second.eq (token "密")) =
      .ok (.b (decide (a.2 = "密"))) := by
    have eq : (V.key "种类" a.2 == V.key "种类" "密") = decide (a.2 = "密") := by
      apply Bool.eq_iff_iff.mpr; simp
    rw [← eq]
    simp only [E.eq,E.second,v,token,E.key,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1]
    rfl
  have sum := sum_exact seen lib env a
  have capped : eval lib s (("格",code a)::env) (lt (.n 3) combined) =
      .ok (.b (decide (3 < b.proposed a))) :=
    eval_at_bin .lt (show eval lib s (("格",code a)::env) (.n 3) = .ok (.n 3)
      by rw [E.n,eval.eq_1];rfl) sum
  rw [limited,eval_cond board,eval_cond plot,eval_cond capped]
  simp only [Pool.visible,decide_eq_true_eq]
  split
  · split
    · split
      · rw [Nat.min_eq_right (by omega),E.n,eval.eq_1];rfl
      · rw [Nat.min_eq_left (by omega)]; exact sum
    · rw [E.n,eval.eq_1];rfl
  · exact sum

theorem row_exact {s b} (seen : Reads s b) (lib : Library) (env : Row) (a : Cell) :
    eval lib s (("格",code a)::env) checkedRow = .ok (cells (b.atCell a)) := by
  have positive : eval lib s (("实际",.n (b.visible a))::("格",code a)::env)
      (lt (.n 0) (v "实际")) = .ok (.b (decide (0 < b.visible a))) := by
    simp only [lt,E.n,v,eval.eq_5,eval.eq_2,eval.eq_1]
    rfl
  rw [checkedRow,eval_at_bind (limited_exact seen lib env a),eval_cond positive]
  simp only [Pool.atCell,decide_eq_true_eq]
  split
  · simp only [E.one,E.pair,v,eval.eq_4,eval.eq_5,eval.eq_2]; rfl
  · rw [E.empty,eval.eq_1];rfl

theorem visible_outside (b : Pool) (a : Cell) (absent : a ∉ b.affected) : b.visible a = 0 := by
  simp [Pool.visible,Pool.proposed,untouched absent]

theorem visible_perm {a b : Pool} (old : a.old.Perm b.old) (minus : a.minus.Perm b.minus)
    (plus : a.plus.Perm b.plus) (q) : a.visible q = b.visible q := by
  simp only [Pool.visible,Pool.proposed,net_perm old minus plus]

end Rule.Ledger
