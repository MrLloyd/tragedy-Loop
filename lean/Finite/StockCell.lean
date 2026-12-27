import Rules.Stock
import Finite.DeathPlot
import Rules.DealSafetyRows

/-! G3 有限格。按原物种和实际位置计量，逐笔累加，零或重复也保留在输入。 -/
namespace Rule.Ledger
open Casting Deal Death Space.Safety
set_option maxRecDepth 8000

abbrev Cell := String × String
abbrev Count := Cell × Nat
def code (a : Cell) := V.pair (.key "位置" a.1) (.key "种类" a.2)
def row (u : Count) := V.pair (code u.1) (.n u.2)
def cells (xs : List Count) := V.many .seq countT (xs.map row)
def measure (a : Cell) (xs : List Count) :=
  (xs.map (fun x => if x.1 = a then x.2 else 0)).sum

theorem encoded {x y} : code x = code y ↔ x = y := by
  simp only [code,V.pair.injEq,V.key.injEq,true_and]
  exact Prod.ext_iff.symm

theorem decode {x} (t : Typed x countT) : ∃ c, x = row c := by
  obtain ⟨key,n,rfl,p,t'⟩ := typed_pair t
  obtain ⟨x,k,rfl,pos,kind⟩ := typed_pair p
  obtain ⟨a,rfl⟩ := typed_key pos
  obtain ⟨k,rfl⟩ := typed_key kind
  obtain ⟨n,rfl⟩ := typed_nat t'
  exact ⟨((a,k),n),rfl⟩

theorem count_rows {xs} (t : Elements xs countT) : ∃ ys : List Count, xs = ys.map row := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨q,rfl⟩ := decode (t x (List.mem_cons_self ..))
    obtain ⟨ys,rfl⟩ := ih (fun y h => t y (List.mem_cons_of_mem _ h))
    exact ⟨q::ys,rfl⟩

theorem decoded {x} (t : Typed x Stock.submitT) : ∃ xs, x = cells xs := by
  obtain ⟨xs,rfl,e⟩ := typed_many t
  obtain ⟨ys,rfl⟩ := count_rows e
  exact ⟨ys,rfl⟩

theorem append (a : Cell) (xs ys) :
    measure a (xs ++ ys) = measure a xs + measure a ys := by
  induction xs with
  | nil => simp [measure]
  | cons x xs ih =>
    unfold measure at ih ⊢
    simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

theorem perm {xs ys} (p : List.Perm xs ys) (a : Cell) :
    measure a xs = measure a ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => unfold measure at ih ⊢;simp only [List.map_cons,List.sum_cons,ih]
  | swap x y xs => simp only [measure,List.map_cons,List.sum_cons,Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem absent {xs a} (missing : a ∉ List.map Prod.fst xs) : measure a xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at missing
    unfold measure at ih ⊢
    simp only [List.map_cons,List.sum_cons,if_neg (Ne.symm missing.1),ih missing.2,Nat.add_zero]

def net (a : Cell) (old minus plus : List Count) :=
  measure a old - measure a minus + measure a plus

theorem untouched {a old plus} (missing : a ∉ List.map Prod.fst (old ++ plus)) (minus) :
    net a old minus plus = 0 := by
  rw [List.map_append,List.mem_append,not_or] at missing
  simp [net,absent missing.1,absent missing.2]

theorem net_perm {xs xs' ys ys' zs zs'} (p : List.Perm xs xs')
    (q : List.Perm ys ys') (r : List.Perm zs zs') (a) :
    net a xs ys zs = net a xs' ys' zs' := by
  rw [net,net,perm p,perm q,perm r]

def sumBody (q : E) :=
  E.cond ((v "扣加项").first.eq q) (.bin .add (v "数") (v "扣加项").second) (v "数")
def stable (lib : Library) (s : Snapshot) (env : Row) (q : E) (a : Cell) :=
  ∀ x n, eval lib s (("扣加项",row x)::("数",.n n)::env) q = .ok (code a)

theorem accumulate {lib s env q a} (key : stable lib s env q a) (x : Count) (n : Nat) :
    eval lib s (("扣加项",row x)::("数",.n n)::env) (sumBody q) =
      .ok (.n (n + if x.1 = a then x.2 else 0)) := by
  have e : eval lib s (("扣加项",row x)::("数",.n n)::env) ((v "扣加项").first.eq q) =
      .ok (.b (code x.1 == code a)) :=
    eval_at_bin .eq
      (show eval lib s (("扣加项",row x)::("数",.n n)::env) (v "扣加项").first = .ok (code x.1)
        by rw [E.first,eval.eq_4,v,eval.eq_2];rfl) (key x n)
  rw [sumBody,eval_cond e]
  simp only [beq_iff_eq,encoded]
  split
  · simp only [eval.eq_5,E.second,eval.eq_4,v,eval.eq_2];rfl
  · rw [Nat.add_zero,v,eval.eq_2];rfl

theorem total_exact {lib s env q a src xs}
    (input : eval lib s env src = .ok (cells xs)) (key : stable lib s env q a) :
    eval lib s env (Stock.total src q) = .ok (.n (measure a xs)) := by
  have run (ys : List Count) (n : Nat) :
      (ys.map row).foldlM (fun r x => eval lib s (("扣加项",x)::("数",r)::env) (sumBody q))
        (.n n) = .ok (.n (n + measure a ys)) := by
    induction ys generalizing n with
    | nil => rfl
    | cons x ys ih =>
      have sum : measure a (x :: ys) = (if x.1 = a then x.2 else 0) + measure a ys := by
        simp only [measure,List.map_cons,List.sum_cons]
      rw [List.map_cons,List.foldlM_cons,accumulate key,sum,← Nat.add_assoc]
      exact ih _
  unfold cells at input
  rw [Stock.total,eval_at_fold input (show eval lib s env (.n 0) = .ok (.n 0) from by rw [E.n,eval.eq_1];rfl)]
  simpa only [Nat.zero_add] using run xs 0

end Rule.Ledger
