import Rules.FriendlyRequestsDecode

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


theorem paid_guard {xs : List Count} {z k n} (here : ((z,k),n) ∈ xs) (positive : 0 < n) :
    0 < measure (z,k) xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [head_measure]
    rcases List.mem_cons.mp here with rfl|h
    · rw [if_pos rfl]; exact Nat.lt_of_lt_of_le positive (Nat.le_add_right ..)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_add_left ..)

theorem positive_raw {lib s env who which a k xs}
    (free : independent "点筹" ((fromCard who).pair which))
    (token : eval lib s env which = .ok (.key "种类" k))
    (place : eval lib s env (fromCard who) = .ok (.key "位置" a))
    (read : s.now.lookup "tokens" = some (cells xs))
    (test : eval lib s env (lt (.n 0) (rawCount who which)) = .ok (.b true)) :
    0 < measure (a,k) xs := by
  have key : eval lib s env ((fromCard who).pair which) = .ok (code (a,k)) :=
    Death.eval_at_bin .pair place token
  rw [lt,eval.eq_5,E.n,eval.eq_1] at test
  change (eval lib s env (rawCount who which) >>= Binary.apply .lt (.n 0)) = _ at test
  obtain ⟨val,ran,pos⟩ := ok_bind test
  rw [rawCount,lookup,Death.eval_at_fold (field_now read)
    (show eval lib s env (.n 0) = .ok (.n 0) by rw [E.n,eval.eq_1];rfl)] at ran
  let P := fun v => Binary.apply .lt (.n 0) v = .ok (.b true) → 0 < measure (a,k) xs
  refine Agree.accumulates P (by intro h; cases h) ran ?_ pos
  intro u x v mem ih step yes
  obtain ⟨⟨⟨z,y⟩,n⟩,here,rfl⟩ := List.mem_map.mp mem
  rcases Progress.or_cond step with ⟨eq,change⟩|⟨_,keep⟩
  · rw [E.eq,eval.eq_5,unaffected free key] at eq
    simp [E.first,Casting.v,eval.eq_4,eval.eq_2,List.lookup_cons,need,row,Bind.bind,Except.bind,
      Unary.apply,Binary.apply,encoded] at eq
    obtain ⟨rfl,rfl⟩ := eq
    simp only [E.second,Casting.v,eval.eq_2,eval.eq_4] at change
    cases change
    exact paid_guard here (by simpa [row,Binary.apply] using yes)
  · rw [Casting.v,eval.eq_2] at keep
    cases keep
    exact ih yes

theorem present_moved {lib s env who out x a xs}
    (free : independent "点筹" ((fromCard who).pair (v "有此种")))
    (place : ∀ x y, eval lib s (("有此种",x)::("累计.有此种",y)::env)
      (fromCard who) = .ok (.key "位置" a))
    (read : s.now.lookup "tokens" = some (cells xs))
    (run : eval lib s env (presentTypes who) = .ok out) (mem : Has x out) :
    ∃ k ∈ kinds, x = V.key "种类" k ∧ 0 < measure (a,k) xs := by
  rw [presentTypes,keep] at run
  obtain ⟨item,prev,_,_,src,seen,body,inside⟩ := unpack run mem
  rw [tokenNames,klist,eval.eq_1] at src
  cases src
  obtain ⟨_,_,_,eq,h⟩ := seen
  cases eq
  obtain ⟨k,listed,rfl⟩ := List.mem_map.mp h
  obtain ⟨live,one⟩ := yes_branch body inside
  have actual := Agree.one_run one inside
  rw [v,eval.eq_2] at actual
  cases actual
  refine ⟨k,listed,rfl,positive_raw free ?_ (place _ _) read live⟩
  rw [v,eval.eq_2]; rfl

theorem moved {b : Pool} {p z k} {places}
    (name : V.key "位置" p ∈ places) (kind : k ∈ kinds)
    (positive : 0 < measure (z,k) b.old)
    (plus : cells b.plus = cells [((p,k),1)]) (minus : cells b.minus = cells [((z,k),1)]) :
    Requests places b := by
  obtain ⟨m,n⟩ := And.intro (injective.mp plus) (injective.mp minus)
  refine ⟨?_,?_⟩
  · intro x h
    rw [m,List.mem_singleton] at h
    subst x
    exact ⟨kind,.inl name⟩
  by_cases guard : k = "护"
  · subst k
    exact .inr ⟨weight_one (by rw [m]; exact Nat.le_refl _),.inr
      ⟨z,positive,by rw [n]; exact paid_guard (List.mem_singleton_self _) (by decide)⟩⟩
  · exact .inl (weight_zero (by rw [m]; simp [weight,guard]))

end Rule.Ledger.Friend
