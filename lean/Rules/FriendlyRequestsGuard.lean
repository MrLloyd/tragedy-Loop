import Rules.FriendlyRequestsActive

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


theorem stock_at {s lib env xs p}
    (read : s.now.lookup "tokens" = some (cells xs))
    (listed : p ∈ characterNames) (who : env.lookup "有护" = some (.key "卡" p)) :
    eval lib s env (Stock.count (v "有护") "护") = .ok (.n (measure (guardAt p) xs)) := by
  apply total_exact (field_now read)
  intro x n
  have name : eval lib s (("扣加项",row x)::("数",.n n)::env) (v "有护") = .ok (.key "卡" p) := by
    rw [v,eval.eq_2,List.lookup_cons,List.lookup_cons]
    change need _ (List.lookup "有护" env) = _
    rw [who];rfl
  exact Death.eval_at_bin .pair (card_value (by decide +kernel) name listed)
    (show eval lib s _ (token "护") = .ok (.key "种类" "护") by rw [token,E.key,eval.eq_1];rfl)

theorem unguarded {s lib env xs}
    (roster : Roster s) (link : ListLink lib) (scope : Scope s.now)
    (read : s.now.lookup "tokens" = some (cells xs))
    (stock : Good (Invariant.entityPlaces s.now) xs)
    (free : eval lib s env freeGuard = .ok (.b true)) : noGuards xs := by
  have none := unnot free
  rw [anyOf,eval.eq_8,at_entities roster link] at none
  change (eval lib s env (.b false) >>= _) = _ at none
  obtain ⟨_,_,scan⟩ := ok_bind none
  have test := (missing_each scan).2
  intro z
  by_cases here : V.key "卡" z ∈ Invariant.entities s.now
  · obtain ⟨_,listed,eq⟩ := scope.crew.listed _ here
    cases eq
    have check := test _ here
    have amount := stock_at (lib := lib) (env := ("有护",.key "卡" z)::("累计." ++ "有护",.b false)::env)
      read listed (by rfl)
    rw [lt,eval.eq_5,amount,E.n,eval.eq_1] at check
    simpa [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply] using check
  · apply absent
    intro m
    obtain ⟨x,hit,same⟩ := List.mem_map.mp m
    have pos := (stock.domain _ hit).2.2
    rw [same] at pos
    rcases pos with loc|⟨_,bad,_⟩
    · obtain ⟨a,seen,e⟩ := List.mem_filterMap.mp loc
      obtain ⟨name,_,rfl⟩ := scope.crew.listed _ seen
      cases e
      exact here seen
    · exact (by decide : "护" ≠ "密") bad

theorem first_card {s lib env k z post ps}
    (roster : Roster s) (link : ListLink lib) (scope : Scope s.now)
    (use : eval lib s env active = .ok ((holder k).pair (V.pair z (.pair post ps))))
    (legal : First (Invariant.entities s.now) ps) :
    ∃ a, CardAt (Invariant.entities s.now) a ∧
      eval lib s env (fromCard victim) = .ok (.key "位置" a) := by
  obtain ⟨a,tail,member,rfl⟩ := legal
  refine ⟨a,member,decoded_place link roster scope (by decide +kernel) (by decide +kernel) ?_ member⟩
  simp only [param,argAt,params,Casting.get,nth,txt,E.key,E.n,E.second,eval.eq_5,eval.eq_4,eval.eq_1,use];rfl

theorem place_guard {s lib env k z post ps} {b : Pool}
    (roster : Roster s) (link : ListLink lib) (scope : Scope s.now)
    (read : s.now.lookup "tokens" = some (cells b.old))
    (stock : Good (Invariant.entityPlaces s.now) b.old)
    (use : eval lib s env active = .ok ((holder k).pair (V.pair z (.pair post ps))))
    (legal : First (Invariant.entities s.now) ps)
    (free : eval lib s env freeGuard = .ok (.b true))
    (run : eval lib s env (Stock.add victim "护" 1) = .ok (cells b.plus)) :
    Requests (Invariant.entityPlaces s.now) b := by
  obtain ⟨a,member,pos⟩ := first_card roster link scope use legal
  simp only [Stock.add,Stock.value,E.one,E.pair,token,E.key,E.n,eval.eq_4,eval.eq_5,eval.eq_1,pos] at run
  have added := injective.mp (show cells b.plus = cells [((a,"护"),1)] from (Except.ok.inj run).symm)
  refine ⟨?_,.inr ⟨weight_one (by rw [added]; exact Nat.le_refl _),
    .inl (unguarded roster link scope read stock free)⟩⟩
  intro x h
  rw [added,List.mem_singleton] at h
  subst x
  exact ⟨(by decide : "护" ∈ kinds),.inl (site_member member)⟩

end Rule.Ledger.Friend
