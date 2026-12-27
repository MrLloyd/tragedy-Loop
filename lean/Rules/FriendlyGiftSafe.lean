import Rules.FriendlyGiftOrigin
namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
set_option maxRecDepth 7000
set_option maxHeartbeats 850000

def sister := V.pair (.key "卡" "妹妹") (.n 1)
def keyIs (e : String × Nat) := (e.1 == "妹妹") && (e.2 == 1)

theorem match_gift {lib s env} (known : eval lib s env holderKey = .ok sister)
    (rows : List (String × Nat)) :
    eval lib s env (matchesGift holderKey rows) = .ok (.b (rows.any keyIs)) := by
  induction rows with
  | nil =>
    rw [matchesGift,List.map_nil,someOf,List.foldr_nil,E.b,eval.eq_1]
    rfl
  | cons a rows ih =>
    obtain ⟨name,i⟩ := a
    have hit : eval lib s env (hasKey holderKey name i) = .ok (.b (keyIs (name,i))) := by
      simp only [hasKey,byKey,E.eq,E.pair,card,E.key,E.n,eval.eq_1,eval.eq_5,known,Bind.bind,
        Except.bind,Pure.pure,Except.pure,Binary.apply,keyIs,sister]
      apply congrArg
      apply congrArg
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,beq_iff_eq,V.pair.injEq,V.key.injEq,V.n.injEq,true_and]
      exact ⟨fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩, fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩⟩
    change eval lib s env (.cond (hasKey holderKey name i) (.b true) (matchesGift holderKey rows)) = _
    rw [Death.eval_cond hit,List.any_cons]
    cases keyIs (name,i)
    · exact ih
    · rw [if_pos rfl,E.b,eval.eq_1]; rfl

def expand (groups : List (List (String × Nat) × E)) :=
  groups.foldr (fun (ks,vs) l => E.cond (matchesGift holderKey ks) vs l) noneRows
def select (groups : List (List (String × Nat) × E)) :=
  groups.foldr (fun (ks,vs) l => if ks.any keyIs then vs else l) noneRows

theorem pick_sister {lib s env} (known : eval lib s env holderKey = .ok sister)
    (groups : List (List (String × Nat) × E)) :
    eval lib s env (expand groups) = eval lib s env (select groups) := by
  induction groups with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨keys,body⟩ := pair
    change eval lib s env (.cond (matchesGift holderKey keys) body (expand rest)) =
      eval lib s env (if keys.any keyIs then body else select rest)
    rw [Death.eval_cond (match_gift known keys)]
    split
    · rfl
    · exact ih

theorem args {lib s user area out x}
    (run : eval lib s [("申请",V.pair user (sister.pair area))] parameters = .ok out)
    (has : Has x out) : otherArgs x := by
  rw [parameters,eval.eq_7] at run
  obtain ⟨others,_,run⟩ := ok_bind run
  rw [eval.eq_7] at run
  obtain ⟨neighbors,_,run⟩ := ok_bind run
  let env : Row := [("友好同区",neighbors),("友好同区他人",others),("申请",user.pair (sister.pair area))]
  have key : eval lib s env holderKey = .ok sister := by
    rw [holderKey,requestArg,E.first,E.second,eval.eq_4,eval.eq_4,v,eval.eq_2]; rfl
  have which : select parameterGroups = otherAdults applicant Friendly.others := by rfl
  change eval lib s env (expand parameterGroups) = .ok out at run
  rw [pick_sister key,which] at run
  exact adults run has

def offersLib := program.library.drop 21
def paramsLib := program.library.drop 22

theorem offer_site : locate "G7.可声明" program.library =
    some (⟨"G7.可声明","使用者及内调",queryT,seqT choiceT,offered⟩,offersLib) := by rfl

theorem params_site : locate "G7.参数" offersLib =
    some (⟨"G7.参数","申请",paramT,seqT argsT,parameters⟩,paramsLib) := by rfl

def SafeUse (u : V) := ∀ z l p, u = .pair sister (.pair z (.pair l p)) → otherArgs p

theorem safe_offer {s q label u} (o : Origin offersLib s q label u) : SafeUse u := by
  intro z l p shape
  have eq := o.value.symm.trans shape
  simp only [V.pair.injEq] at eq
  obtain ⟨which,_,_,rfl⟩ := eq
  obtain ⟨arg,req,ran⟩ := extracted params_site o.offered
  obtain ⟨user,pair,h,_,tail⟩ := joined req
  obtain ⟨key,value,h',keyEq,_⟩ := joined tail
  have same := Except.ok.inj (keyEq.symm.trans o.key)
  rw [h,h',same,which] at ran
  exact args ran o.mem

end Rule.Friendly.Evidence.Gift
