import Finite.StockTransfer

namespace Rule.Ledger

theorem debits_perm {us vs} (p : List.Perm us vs) : (debits us).Perm (debits vs) :=
  p.flatMap_right Slip.debit

theorem credits_perm {xs ys us vs} (stock : List.Perm xs ys) (p : List.Perm us vs) :
    (credits xs us).Perm (credits ys vs) := by
  have check : within xs (debits us) = within ys (debits vs) := by
    funext q
    simp only [within,perm stock,perm (debits_perm p)]
  have eq : accepted xs (debits us) = accepted ys (debits vs) := by
    funext u
    rw [accepted,accepted,check]
  rw [credits,credits,eq]
  exact p.flatMap_right _

theorem credited_perm {xs ys us vs} (stock : List.Perm xs ys) (p : List.Perm us vs) (a) :
    net a xs (debits us) (credits xs us) = net a ys (debits vs) (credits ys vs) :=
  net_perm stock (debits_perm p) (credits_perm stock p) a

def Ordinary (u : Slip) := u.credit = [] ∨ u.debit = []
def ordinaryGains (us : List Slip) := us.flatMap Slip.credit

theorem ordinary {old out us} (ok : ∀ u ∈ us, Ordinary u) :
    us.flatMap (accepted old out) = ordinaryGains us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.flatMap_cons,ih (fun x hx => ok _ (List.mem_cons_of_mem _ hx))]
    rcases ok u (List.mem_cons_self ..) with h|h <;> simp [ordinaryGains,accepted,h]

structure UnitShift (u : Slip) (src dst : Cell) : Prop where
  spent : u.debit = [(src,1)]
  into : u.credit = [(dst,1)]

theorem isolated {old u us src dst} (shift : UnitShift u src dst)
    (other : ∀ r ∈ us, Ordinary r) :
    let n := measure src old
    let d := measure src (debits us)
    let sent := min (n-d) 1
    credits old (u::us) = (if sent = 1 then [(dst,1)] else []) ++ ordinaryGains us ∧
      n - measure src (debits (u::us)) = (n-d) - sent := by
  dsimp only
  have total : measure src (debits (u::us)) = measure src (debits us) + 1 := by
    rw [debits,List.flatMap_cons,append,shift.spent]
    have e : measure src [(src,1)] = 1 := by simp [measure]
    rw [e,Nat.add_comm]; rfl
  constructor
  · rw [credits,List.flatMap_cons,ordinary other,accepted,shift.spent,shift.into]
    simp only [List.all_cons,List.all_nil,Bool.and_true,within,total,decide_eq_true_eq]
    split <;> split <;> first | rfl | omega
  · rw [total]
    exact (sent_one _ _).2

theorem any_order {old us u rest src dst}
    (p : List.Perm us (u::rest)) (shift : UnitShift u src dst) (other : ∀ r ∈ rest, Ordinary r) :
    let n := measure src old
    let d := measure src (debits rest)
    let sent := min (n-d) 1
    (credits old us).Perm ((if sent = 1 then [(dst,1)] else []) ++ ordinaryGains rest) ∧
      n - measure src (debits us) = (n-d) - sent := by
  dsimp only
  obtain ⟨h,q⟩ := isolated (old:=old) shift other
  rw [← h,perm (debits_perm p)]
  exact ⟨credits_perm (List.Perm.refl old) p,q⟩

theorem guard_conserved (n : Nat) (room : n ≤ 1) :
    n - 1 + min n 1 = n ∧ n - 1 + min n 1 ≤ 1 ∧ n + min (1-n) 1 = 1 := by omega

end Rule.Ledger
