import Finite.StockCell
import Rules.Forced

/-! 强制项按原格竞争。先全量收集扣项，逐个来源检查其占用的格。
    所有权属、标签、移动和后续字段都是参数。 -/
namespace Rule.Ledger
open Casting Deal Death Round Space.Safety
set_option maxRecDepth 10000
set_option maxHeartbeats 700000

structure Slip where
  header : V
  tags : V
  credit : List Count
  debit : List Count
  effects : V

def Slip.encode (u : Slip) :=
  V.pair u.header (.pair u.tags (.pair (cells u.credit) (.pair (cells u.debit) u.effects)))

def packedSlips (us : List Slip) := V.many .seq (Joint.part jointT) (us.map Slip.encode)
def debits (us : List Slip) := us.flatMap Slip.debit
def within (old out : List Count) (q : Count) := decide (measure q.1 out ≤ measure q.1 old)
def accepted (old out : List Count) (u : Slip) :=
  if u.debit.all (within old out) then u.credit else []
def credits (old : List Count) (us : List Slip) := us.flatMap (accepted old (debits us))

theorem decode_slip {x} (t : Typed x (Joint.part jointT)) : ∃ u : Slip, x = u.encode := by
  obtain ⟨a,b,rfl,_,b'⟩ := typed_pair t
  obtain ⟨c,d,rfl,_,d'⟩ := typed_pair b'
  obtain ⟨e,f,rfl,e',f'⟩ := typed_pair d'
  obtain ⟨g,h,rfl,g',_⟩ := typed_pair f'
  obtain ⟨plus,rfl⟩ := decoded e'
  obtain ⟨minus,rfl⟩ := decoded g'
  exact ⟨⟨a,c,plus,minus,h⟩,rfl⟩

theorem decode_slips {x} (t : Typed x (Joint.row jointT)) : ∃ us, x = packedSlips us := by
  obtain ⟨xs,rfl,ts⟩ := typed_many t
  suffices ∃ us : List Slip, xs = us.map Slip.encode by
    obtain ⟨us,rfl⟩ := this
    exact ⟨us,rfl⟩
  clear t
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨q,rfl⟩ := decode_slip (ts x (List.mem_cons_self ..))
    obtain ⟨ys,rfl⟩ := ih (fun y h => ts y (List.mem_cons_of_mem _ h))
    exact ⟨q::ys,rfl⟩

def debitExpr (xs : E) := flat "五项" xs countT (jointData (v "五项")).second.first

theorem debit_exact {lib s env us src} (list : eval lib s env src = .ok (packedSlips us)) :
    eval lib s env (debitExpr src) = .ok (cells (debits us)) := by
  unfold packedSlips at list
  rw [debitExpr,cells,debits,List.map_flatMap]
  apply Deal.Evidence.flat_rows list
  intro x _ prior
  refine ⟨countT,?_⟩
  simp only [jointData,v,E.second,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,beq_self_eq_true]
  rfl

def creditCheck :=
  let src := (v "占用项").first
  le (Stock.total (v "同批扣") src) (Stock.total (f "tokens") src)

theorem covered_exact {lib s env old out}
    (stock : s.now.lookup "tokens" = some (cells old))
    (debit : List.lookup "同批扣" env = some (cells out))
    (x : Count) (r : V) :
    eval lib s (("占用项",row x)::("累计.占用项",r)::env) creditCheck =
      .ok (.b (within old out x)) := by
  let context := ("占用项",row x)::("累计.占用项",r)::env
  have key : stable lib s context (v "占用项").first x.1 := by
    intro _ _
    simp only [context,v,E.first,eval.eq_4,eval.eq_2]
    rfl
  have arg : eval lib s context (v "同批扣") = .ok (cells out) := by
    rw [v,eval.eq_2]
    change need _ (env.lookup "同批扣") = _
    rw [debit];rfl
  exact eval_at_bin .le (total_exact arg key) (total_exact (Deal.Evidence.field_now stock) key)

theorem cover_all {lib s env old out src ys}
    (stock : s.now.lookup "tokens" = some (cells old))
    (debit : List.lookup "同批扣" env = some (cells out))
    (data : eval lib s env src = .ok (cells ys)) :
    eval lib s env (allOf "占用项" src creditCheck) = .ok (.b (ys.all (within old out))) := by
  have loop (xs : List Count) (b : Bool) :
      (xs.map row).foldlM (fun r x => eval lib s (("占用项",x)::("累计.占用项",r)::env)
        (both (acc "占用项") creditCheck)) (.b b) =
          .ok (.b (b && xs.all (within old out))) := by
    induction xs generalizing b with
    | nil => cases b <;> rfl
    | cons x xs ih =>
      have e : eval lib s (("占用项",row x)::("累计.占用项",.b b)::env) (acc "占用项") = .ok (.b b) :=
        by rw [acc,v,eval.eq_2];rfl
      rw [List.map_cons,List.foldlM_cons,both,eval_cond e,covered_exact stock debit,
        List.all_cons,← Bool.and_assoc]
      cases b
      · rw [if_neg (by decide),E.b,eval.eq_1]
        exact ih false
      · exact ih (within old out x)
  unfold cells at data
  rw [allOf,eval_at_fold data (show eval lib s env (.b true) = .ok (.b true) by rw [E.b,eval.eq_1];rfl)]
  simpa only [Bool.true_and] using loop ys true

theorem credit_exact {lib s env old us}
    (stock : s.now.lookup "tokens" = some (cells old))
    (data : s.now.lookup "jointChoice" = some (packedSlips us)) :
    eval lib s env (forcedCredits (f "jointChoice") (debitExpr (f "jointChoice"))) =
      .ok (cells (credits old us)) := by
  have posted := debit_exact (lib:=lib) (env:=env) (Deal.Evidence.field_now data)
  rw [forcedCredits,eval_at_bind posted]
  conv => rhs;rw [cells,credits,List.map_flatMap]
  unfold packedSlips at data
  apply Deal.Evidence.flat_rows (Deal.Evidence.field_now data)
  intro x _ prev
  let ctx := ("五项",x.encode)::("累计.五项",V.many .seq countT prev)::
    ("同批扣",cells (debits us))::env
  have debit : ctx.lookup "同批扣" = some (cells (debits us)) := rfl
  have d : eval lib s ctx (jointData (v "五项")).second.first = .ok (cells x.debit) :=
    by simp only [ctx,jointData,v,E.second,E.first,eval.eq_2,eval.eq_4];rfl
  refine ⟨countT,?_⟩
  change eval lib s ctx (.cond (allOf "占用项" (jointData (v "五项")).second.first creditCheck)
    (jointData (v "五项")).first Stock.noCounts) = _
  rw [eval_cond (cover_all stock debit d)]
  unfold accepted
  split
  · simp only [jointData,v,E.second,E.first,eval.eq_2,eval.eq_4];rfl
  · rw [Stock.noCounts,E.empty,eval.eq_1];rfl

theorem sent_one (n removed : Nat) :
    (if removed + 1 ≤ n then 1 else 0) = min (n - removed) 1 ∧
    n - (removed+1) = (n-removed) - min (n-removed) 1 := by
  split <;> omega

end Rule.Ledger
