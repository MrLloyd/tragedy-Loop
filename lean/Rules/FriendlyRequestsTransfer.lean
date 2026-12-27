import Rules.FriendlyRequestsGuard

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


theorem approval_key {s lib env k name i}
    (tag : eval lib s env active.first = .ok (holder k))
    (called : eval lib s env (explicit name i) = .ok (.b true)) :
    k = (name,i) := by
  have eq := Except.ok.inj (tag.symm.trans (explicit_eq called))
  exact Prod.ext (V.key.inj (V.pair.inj eq).1).2 (V.n.inj (V.pair.inj eq).2)

theorem expense {s lib env ys}
    (app : eval lib s env appraises = .ok (.b true))
    (spent : eval lib s env deductions = .ok (cells ys)) :
    eval lib s env (tokenMove victim (param 2)) = .ok (cells ys) := by
  have tag : eval lib s env active.first = .ok (holder ("鉴别员",1)) := explicit_eq (and_yes app).1
  simp only [deductions,firstOf,List.foldr_cons,List.foldr_nil] at spent
  have notOther : ∀ name i, ("鉴别员",1) ≠ (name,i) →
      eval lib s env (explicit name i) ≠ .ok (.b true) :=
    fun _ _ ne h => ne (approval_key tag h)
  rcases Progress.or_cond spent with ⟨calm,_⟩|⟨_,spent⟩
  · rw [either,Friendly.skill,Death.eval_cond (matches_key tag _),if_neg (by decide)] at calm
    have signed := (and_yes calm).1
    change eval lib s env (matchesGift active.first [("医生",1),("教师",1)]) = _ at signed
    rw [matches_key tag] at signed
    exact False.elim ((by decide : [("医生",1),("教师",1)].contains ("鉴别员",1) ≠ true)
      (V.b.inj (Except.ok.inj signed)))
  rcases Progress.or_cond spent with ⟨self,_⟩|⟨_,spent⟩
  · exact False.elim (notOther _ _ (by decide) self)
  rcases Progress.or_cond spent with ⟨self,_⟩|⟨_,spent⟩
  · exact False.elim (notOther _ _ (by decide) self)
  rcases Progress.or_cond spent with ⟨self,_⟩|⟨_,spent⟩
  · exact False.elim (notOther _ _ (by decide) (and_yes self).1)
  rw [Death.eval_cond app,if_pos rfl] at spent
  exact spent

theorem transfer {s lib env z post ps} {b : Pool}
    (roster : Roster s) (link : ListLink lib) (scope : Scope s.now)
    (use : eval lib s env active = .ok ((holder ("鉴别员",1)).pair (V.pair z (.pair post ps))))
    (legal : Appraised (Invariant.entities s.now) b.old ps)
    (app : eval lib s env appraises = .ok (.b true))
    (run : eval lib s env (tokenMove secondary (param 2)) = .ok (cells b.plus))
    (spent : eval lib s env deductions = .ok (cells b.minus)) :
    Requests (Invariant.entityPlaces s.now) b := by
  obtain ⟨a,p,k,m,n,kind,rfl⟩ := legal
  have one : eval lib s env (param 0) = .ok (word a) := by
    simp only [param,argAt,params,Casting.get,nth,txt,E.key,E.n,E.second,eval.eq_5,eval.eq_4,eval.eq_1,use];rfl
  have two : eval lib s env (param 1) = .ok (word p) := by
    simp only [param,argAt,params,Casting.get,nth,txt,E.key,E.n,E.second,eval.eq_5,eval.eq_4,eval.eq_1,use];rfl
  have three : eval lib s env (param 2) = .ok (word k) := by
    simp only [param,argAt,params,Casting.get,nth,txt,E.key,E.n,E.second,eval.eq_5,eval.eq_4,eval.eq_1,use];rfl
  have pos : eval lib s env (fromCard victim) = .ok (.key "位置" a) :=
    decoded_place link roster scope (by decide +kernel) (by decide +kernel) one m
  have target : eval lib s env (fromCard secondary) = .ok (.key "位置" p) :=
    decoded_place link roster scope (by decide +kernel) (by decide +kernel) two n
  rcases kind with rfl|⟨valid,positive⟩
  · have ne := (and_yes app).2
    rw [neg,no,eval.eq_4,E.eq,eval.eq_5,three,txt,E.key,eval.eq_1] at ne
    simp [word,Pure.pure,Except.pure,Bind.bind,Except.bind,Binary.apply,Unary.apply] at ne
  have paid := expense app spent
  have token := decode_token (by decide +kernel) three valid
  simp only [tokenMove,Stock.value,E.one,E.pair,E.n,eval.eq_4,eval.eq_5,eval.eq_1,
    target,pos,token] at run paid
  exact moved (site_member n) valid positive (Except.ok.inj run).symm (Except.ok.inj paid).symm

end Rule.Ledger.Friend
