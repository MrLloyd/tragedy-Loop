import Finite.StockCertificate
import Rules.DeathFlow
import Rules.ProgressFlat

namespace Rule.Ledger
open Casting Deal Death Space.Safety Space.Cost
set_option maxRecDepth 9000
set_option maxHeartbeats 650000

def remaining (spent : List V) (x : Count) := x.2 - spent.count (code x.1)
def less (spent : List V) (x : Count) : List Count :=
  if 0 < remaining spent x then [(x.1,remaining spent x)] else []

theorem remaining_le (spent x) : remaining spent x ≤ x.2 := Nat.sub_le ..

theorem fewer_cells (spent xs) : ((List.flatMap (less spent) xs).map Prod.fst).Sublist
    (xs.map Prod.fst) := by
  induction xs with
  | nil => exact List.Sublist.refl []
  | cons x xs ih =>
    rw [List.flatMap_cons,less]
    split
    · exact ih.cons₂ _
    · exact ih.cons _

theorem fewer_guards (spent xs) : weight (List.flatMap (less spent) xs) ≤ weight xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,less,weight]
    split
    · rw [List.cons_append,List.nil_append,weight]
      apply Nat.add_le_add _ ih
      dsimp only
      split
      · exact remaining_le ..
      · exact Nat.le_refl _
    · rw [List.nil_append]
      exact Nat.le_trans ih (Nat.le_add_left ..)

theorem still_good {places xs} (spent) (prev : Good places xs) :
    Good places (xs.flatMap (less spent)) := by
  refine ⟨prev.single.sublist (fewer_cells ..),?_,Nat.le_trans (fewer_guards ..) prev.guard⟩
  intro q mem
  obtain ⟨x,h,test⟩ := List.mem_flatMap.mp mem
  have allowedX := prev.domain x h
  unfold less at test
  split at test
  · cases List.mem_singleton.mp test
    exact ⟨allowedX.1,by assumption,allowedX.2.2.imp_right (fun v =>
      ⟨v.1,v.2.1,Nat.le_trans (remaining_le ..) v.2.2⟩)⟩
  · contradiction

def rest :=
  let t := v "护卫格"
  sub t.second (.bin .count (v "已耗") t.first)
def minusRow :=
  E.cond (lt (.n 0) rest) (.one .seq ((v "护卫格").first.pair rest)) (.empty .seq countT)

theorem minus_row_exact (lib s env x spent) (p : V) :
    eval lib s (("护卫格",row x)::("累计.护卫格",p)::("已耗",.many .seq Stock.countKeyT spent)::env)
      minusRow = .ok (cells (less spent x)) := by
  let r := ("护卫格",row x)::("累计.护卫格",p)::("已耗",V.many .seq Stock.countKeyT spent)::env
  have e : eval lib s r rest = .ok (.n (remaining spent x)) := by
    simp only [rest,sub,E.first,E.second,v,eval.eq_5,eval.eq_4,eval.eq_2]
    rfl
  have pos : eval lib s r (lt (.n 0) rest) = .ok (.b (decide (0 < remaining spent x))) :=
    eval_at_bin .lt (show eval lib s r (.n 0) = .ok (.n 0) by rw [E.n,eval.eq_1];rfl) e
  change eval lib s r minusRow = _
  rw [minusRow,eval_cond pos]
  simp only [less,decide_eq_true_eq]
  split
  · rw [E.one,eval.eq_4,E.pair,eval.eq_5,e,E.first,eval.eq_4,v,eval.eq_2];rfl
  · rw [E.empty,eval.eq_1];rfl

theorem charged {lib s env out xs}
    (stock : s.now.lookup "tokens" = some (cells xs))
    (run : eval lib s env minusGuards = .ok out) :
    ∃ spent, out = cells (xs.flatMap (less spent)) := by
  rw [minusGuards,eval.eq_7] at run
  obtain ⟨_,paid,post⟩ := ok_bind run
  unfold collect at paid
  obtain ⟨_,_,spent,_,rfl,_⟩ := Deal.Evidence.flat_trace paid
  refine ⟨spent,Except.ok.inj (post.symm.trans ?_)⟩
  rw [cells,List.map_flatMap]
  unfold cells at stock
  apply Deal.Evidence.flat_rows (Deal.Evidence.field_now stock)
  intro x _ prev
  exact ⟨countT,minus_row_exact lib s env x spent (.many .seq countT prev)⟩

theorem paid_good {lib s env out xs places}
    (stock : s.now.lookup "tokens" = some (cells xs)) (before : Good places xs)
    (run : eval lib s env minusGuards = .ok out) :
    ∃ ys, out = cells ys ∧ Good places ys := by
  obtain ⟨spent,rfl⟩ := charged stock run
  exact ⟨_,rfl,still_good spent before⟩

end Rule.Ledger
