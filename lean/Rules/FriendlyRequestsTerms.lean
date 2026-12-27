import Rules.FriendlyRequestsAppraise

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


theorem parameter_domain {s env k out ps xs}
    (scope : Scope s.now) (read : s.now.lookup "tokens" = some (cells xs))
    (known : eval paramsLib s env holderKey = .ok (holder k))
    (own : From (Invariant.entities s.now) paramsLib s env neighbors)
    (other : From (Invariant.entities s.now) paramsLib s env others)
    (rows : ∃ t vs, eval paramsLib s env others = .ok (.many .seq t vs))
    (run : eval paramsLib s env (expand parameterGroups) = .ok out) (seen : Has ps out) :
    Legal (Invariant.entities s.now) xs k ps := by
  rw [pick_body known] at run
  refine ⟨fun mem => ordinary_arg scope own other (ordinary_body mem) run seen,?_,?_,?_⟩
  · rintro rfl
    rw [special_table.1] at run
    exact media_arg scope own run seen
  · rintro rfl
    rw [special_table.2.1] at run
    exact second_arg scope own run seen
  · rintro rfl
    rw [special_table.2.2] at run
    obtain ⟨_,_,value⟩ := rows
    exact appraisal_arg scope read value (fun _ h => other _ _ value ⟨_,_,_,rfl,h⟩) run seen

theorem parameters_exact {s user area out ps xs} {k : Key}
    (scope : Scope s.now) (read : s.now.lookup "tokens" = some (cells xs))
    (actor : V.key "卡" k.1 ∈ Invariant.entities s.now)
    (run : eval paramsLib s [("申请",V.pair user ((holder k).pair area))] parameters = .ok out)
    (seen : Has ps out) :
    Legal (Invariant.entities s.now) xs k ps := by
  rw [parameters,eval.eq_7] at run
  obtain ⟨p,built,run⟩ := ok_bind run
  rw [eval.eq_7] at run
  obtain ⟨q,union,run⟩ := ok_bind run
  let env : Row := [("友好同区",q),("友好同区他人",p),("申请",user.pair ((holder k).pair area))]
  have tag : eval paramsLib s env holderKey = .ok (holder k) := by
    rw [holderKey,requestArg,E.first,E.second,eval.eq_4,eval.eq_4,v,eval.eq_2];rfl
  have allo : ∀ a, Has a p → a ∈ Invariant.entities s.now :=
    fun a h => source_ok ⟨_,_,rfl,rfl,rfl⟩ scope built h
  have alln : ∀ a, Has a q → a ∈ Invariant.entities s.now := by
    intro a h
    rcases Agree.from_cat union h with ⟨_,one,here⟩|⟨_,rest,there⟩
    · have x := Agree.one_run one here
      simp only [holderKey,requestArg,E.first,E.second,v,eval.eq_2,eval.eq_4] at x
      cases x
      exact actor
    · rw [others,v,eval.eq_2] at rest
      cases rest
      exact allo _ there
  obtain ⟨a,_,vs,_,rfl,_⟩ := keep_sublist built
  refine parameter_domain scope read tag ?_ ?_ ?_ run seen
  · intro _ x ev h
    rw [neighbors,v,eval.eq_2] at ev
    cases ev
    exact alln _ h
  · intro _ x ev h
    rw [others,v,eval.eq_2] at ev
    cases ev
    exact allo _ h
  · refine ⟨cardT,vs,?_⟩
    rw [others,v,eval.eq_2]; rfl

def Approved (es : List V) (xs : List Count) (u : V) :=
  ∀ (k : Key) (z post ps : V), u = (holder k).pair (z.pair (post.pair ps)) → Legal es xs k ps

theorem from_origin {s q l u xs}
    (scope : Scope s.now) (read : s.now.lookup "tokens" = some (cells xs))
    (o : Origin offersLib s q l u)
    (allowed : o.a ∈ Invariant.entities s.now) : Approved (Invariant.entities s.now) xs u := by
  intro k z post ps shape
  have eq := o.value.symm.trans shape
  simp only [V.pair.injEq] at eq
  obtain ⟨which,_,_,rfl⟩ := eq
  obtain ⟨arg,req,ran⟩ := extracted params_site o.offered
  obtain ⟨user,pair,h,_,tail⟩ := joined req
  obtain ⟨key,value,h',keyEq,_⟩ := joined tail
  have same := Except.ok.inj (keyEq.symm.trans o.key)
  rw [h,h',same,which] at ran
  have name := (V.pair.inj which).1
  rw [name] at allowed
  exact parameters_exact scope read allowed ran o.mem

end Rule.Ledger.Friend
