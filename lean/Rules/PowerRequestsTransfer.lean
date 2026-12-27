import Rules.PowerRequestsBase
import Rules.FriendlyRequestsMove

namespace Rule.Ledger.Power
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Round
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

theorem carried_kind {lib s env who out x a xs}
    (free : independent "点筹" ((fromCard who).pair (v "可移交物")))
    (place : ∀ x y, eval lib s (("可移交物",x)::("累计.可移交物",y)::env)
      (fromCard who) = .ok (.key "位置" a))
    (read : s.now.lookup "tokens" = some (cells xs))
    (run : eval lib s env (carried who) = .ok out) (mem : Has x out) :
    ∃ k ∈ Ledger.kinds, x = V.key "种类" k ∧ 0 < measure (a,k) xs := by
  obtain ⟨_,prev,src,seen,good⟩ := Agree.kept run mem
  rw [Round.kinds,klist,eval.eq_1] at src
  cases src
  obtain ⟨_,_,_,eq,h⟩ := seen
  cases eq
  obtain ⟨k,listed,rfl⟩ := List.mem_map.mp h
  refine ⟨k,listed,rfl,Friend.positive_raw free ?_ (place _ _) read good⟩
  rw [v,eval.eq_2]
  rfl

theorem unit_cell {lib s env addr name kind k}
    (loc : eval lib s env addr = .ok (.key "位置" name))
    (tok : eval lib s env kind = .ok (.key "种类" k)) :
    eval lib s env (Stock.value addr kind (.n 1)) = .ok (cells [((name,k),1)]) := by
  rw [Stock.value,E.one,eval.eq_4,E.pair,eval.eq_5,E.pair,eval.eq_5,loc,tok,E.n,eval.eq_1]
  rfl

theorem shift {lib s env src dst kind z p k old u}
    (toCard : V.key "卡" p ∈ Invariant.entities s.now)
    (tag : k ∈ Ledger.kinds) (available : 0 < measure (z,k) old)
    (fromKey : eval lib s env src = .ok (.key "位置" z))
    (toKey : eval lib s env dst = .ok (.key "位置" p))
    (tok : eval lib s env kind = .ok (.key "种类" k))
    (run : eval lib s env (transfer src dst kind) = .ok u) : Payload s.now old u := by
  apply charges run
  intro credit debit a b
  exact .inr ⟨p,z,k,site_member toCard,tag,available,
    Except.ok.inj (a.symm.trans (unit_cell toKey tok)),
    Except.ok.inj (b.symm.trans (unit_cell fromKey tok))⟩

theorem single_line {lib s env dst kind loc k n out r}
    (address : Place r loc) (tag : plain k = true)
    (locate : eval lib s env dst = .ok loc) (token : eval lib s env kind = .ok k)
    (run : eval lib s env (Stock.value dst kind n) = .ok out) : Certified r out := by
  intro x m
  obtain ⟨_,_,pair,_,rfl⟩ := Agree.pair_run (Agree.one_run run m)
  obtain ⟨_,_,whereAt,kind,rfl⟩ := Agree.pair_run pair
  rw [locate] at whereAt
  rw [token] at kind
  cases whereAt; cases kind
  rintro _ _ eq _ _ e
  cases eq; cases e
  exact ⟨address,tag⟩

theorem card_site {lib s env x a} (ready : Scope s.now)
    (known : a ∈ Invariant.entities s.now)
    (free : independent "卡注入" x)
    (read : eval lib s env x = .ok a) :
    ∃ p ∈ characterNames, a = V.key "卡" p ∧
      eval lib s env (fromCard x) = .ok (.key "位置" p) := by
  obtain ⟨p,m,rfl⟩ := ready.crew.listed _ known
  exact ⟨p,m,rfl,card_value free read m⟩

theorem added {lib s env x a k out n} (ready : Scope s.now)
    (known : a ∈ Invariant.entities s.now)
    (tag : plain (.key "种类" k) = true)
    (free : independent "卡注入" x)
    (read : eval lib s env x = .ok a)
    (run : eval lib s env (Stock.add x k n) = .ok out) : Certified s.now out := by
  obtain ⟨_,_,rfl,loc⟩ := card_site ready known free read
  exact single_line (.inl (site_member known)) tag loc
    (by rw [token,E.key,eval.eq_1];rfl) run

theorem clean {lib s env test src out x}
    (run : eval lib s env (enabled test src) = .ok out) (h : Has x out) :
    eval lib s env test = .ok (.b true) ∧ eval lib s env src = .ok out := by
  rcases or_cond run with yes|⟨_,no⟩
  · exact yes
  · exact False.elim (void no h)

end Rule.Ledger.Power
