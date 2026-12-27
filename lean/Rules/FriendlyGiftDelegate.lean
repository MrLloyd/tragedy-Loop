import Rules.FriendlyGiftSafe
namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
set_option maxRecDepth 7000
set_option maxHeartbeats 750000

def NotSister (u : V) := ∀ data, u ≠ .pair sister data
def Safe (u : V) := ∀ data, u = .pair sister data →
    ∃ z l p, data = .pair z (.pair l p) ∧ otherArgs p
def Valid (s : State) (P : V → Prop) :=
  ∀ u, s.now.lookup "activeUse" = some (.just u) → P u

theorem lookup_origin {s env q label result}
    (run : eval program.library s env (declaredUse q label) = .ok result) :
    (eval program.library s env emptyUse = .ok result) ∨
    ∃ input tag, eval program.library s env q = .ok input ∧
      Nonempty (Origin offersLib s input tag result) := by
  rw [declaredUse,Deal.lookup,eval.eq_8] at run
  obtain ⟨table,source,rest⟩ := ok_bind run
  obtain ⟨input,query,raw⟩ := extracted offer_site source
  split at rest <;> try contradiction
  obtain ⟨_,init,rest⟩ := ok_bind rest
  let Goal := fun r =>
    eval program.library s env emptyUse = .ok r ∨
    ∃ input tag, eval program.library s env q = .ok input ∧ Nonempty (Origin offersLib s input tag r)
  refine Agree.accumulates Goal (.inl init) rest ?_
  intro a x b hx ih e
  rw [eval.eq_6] at e
  obtain ⟨_,_,e⟩ := ok_bind e
  split at e <;> try contradiction
  split at e
  · rw [E.second,eval.eq_4] at e
    obtain ⟨r,read,value⟩ := ok_bind e
    simp only [v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Except.ok.injEq] at read
    subst r
    cases x <;> try contradiction
    cases value
    exact .inr ⟨input,_,query,from_offer raw ⟨_,_,_,rfl,hx⟩⟩
  · have read : eval program.library s (("取声明",x)::("命中." ++ "取声明",a)::env)
        (v ("命中." ++ "取声明")) = .ok a := by rw [v,eval.eq_2]; rfl
    rw [read] at e
    cases e
    exact ih

theorem fallback {lib s env result}
    (run : eval lib s env emptyUse = .ok result) : NotSister result := by
  intro data eq
  subst result
  rw [emptyUse] at run
  obtain ⟨a,b,shape,key,_⟩ := joined run
  cases shape
  obtain ⟨c,_,same,first,_⟩ := joined key
  cases same
  rw [card,E.key,eval.eq_1] at first
  exact (by simp : V.key "卡" "" ≠ V.key "卡" "妹妹") (Except.ok.inj first)

theorem safe_declaration {s env q label result}
    (run : eval program.library s env (declaredUse q label) = .ok result) :
    Safe result := by
  rcases lookup_origin run with none|⟨_,_,_,⟨o⟩⟩
  · exact fun _ h => False.elim (fallback none _ h)
  intro data eq
  have info := (V.pair.inj (eq.symm.trans o.value)).2
  exact ⟨o.z,o.later,o.params,info,safe_offer o _ _ _ (eq.trans (congrArg (V.pair sister) info))⟩

theorem active_one {lib s env v} (run : eval lib s env active = .ok v)
    {data} (isSis : v = .pair sister data) :
    s.now.lookup "activeUse" = some (.just v) := by
  rw [active,Casting.get,eval.eq_5] at run
  obtain ⟨candidate,atUse,run⟩ := ok_bind run
  obtain ⟨u,initial,done⟩ := ok_bind run
  rw [f,eval.eq_3,readAt] at atUse
  cases candidate <;> try contradiction
  case null =>
    cases done
    exact False.elim (fallback initial _ isSis)
  case just =>
    cases done
    exact need_hit atUse

theorem sister_text {lib s env} (run : eval lib s env (asCard (param 0)) =
    .ok (.key "卡" "妹妹")) :
    ∃ alt, eval lib s alt (param 0) = .ok (.key "文本" "妹妹") := by
  rw [asCard,typed,eval.eq_8] at run
  obtain ⟨_,_,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  rw [card,E.key,eval.eq_1] at rest
  let Goal := fun c => c = V.key "卡" "妹妹" →
    ∃ alt, eval lib s alt (param 0) = .ok (.key "文本" "妹妹")
  refine Agree.accumulates Goal (by intro h; simp at h) rest ?_ rfl
  intro u x z _ ih step got
  subst z
  rw [eval.eq_6] at step
  obtain ⟨_,test,e⟩ := ok_bind step
  split at e <;> try contradiction
  split at e
  · rename_i ok
    rw [ok,E.eq,eval.eq_5] at test
    simp only [v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Except.ok.injEq] at e
    subst x
    obtain ⟨text,read,more⟩ := ok_bind test
    obtain ⟨p,chosen,out⟩ := ok_bind more
    simp [Binary.apply] at out
    simp [Deal.text,v,eval.eq_4,eval.eq_2,List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply] at read
    exact ⟨_,chosen.trans (congrArg Except.ok (out.symm.trans read.symm))⟩
  · have prior : eval lib s (("卡名",x)::("解." ++ "卡名",u)::env) (v ("解." ++ "卡名")) =
        .ok u := by rw [v,eval.eq_2]; rfl
    rw [prior] at e
    exact ih (Except.ok.inj e)

theorem no_self {s env l result} (ok : Valid s Safe)
    (grant : (atPoint s 205).now.lookup "activeUse" = s.now.lookup "activeUse")
    (was : ∃ data, s.now.lookup "activeUse" = some (.just (.pair sister data)))
    (run : eval program.library (atPoint s 205) env (declaredUse asDelegate l) = .ok result) :
    NotSister result := by
  rcases lookup_origin run with none|⟨q,tag,query,⟨o⟩⟩
  · exact fallback none
  rw [asDelegate] at query
  obtain ⟨owner,optional,shape,_,q'⟩ := joined query
  rw [eval.eq_4] at q'
  obtain ⟨key,item,eq⟩ := ok_bind q'
  cases eq
  subst q
  intro data self
  have matching := delegation o
  have same := (V.pair.inj (o.value.symm.trans self)).1
  rw [matching,same] at item
  obtain ⟨a,_,eq,read,_⟩ := joined item
  have e : a = .key "卡" "妹妹" := (V.pair.inj eq).1.symm
  rw [e] at read
  obtain ⟨alt,h⟩ := sister_text read
  obtain ⟨d,seen⟩ := was
  obtain ⟨z,late,p,info,_,name,tail,ne,args⟩ := ok _ seen d rfl
  rw [info,args] at seen
  have activeEval : eval program.library (atPoint s 205) alt active = .ok
      (.pair sister (.pair z (.pair late (.many .seq Casting.textT (.key "文本" name :: tail))))) := by
    rw [active,Casting.get,eval.eq_5,f,eval.eq_3,readAt,grant,seen]
    simp only [emptyUse,card,area,txt,E.key,args0,E.empty,E.n,E.pair,eval.eq_1,eval.eq_5]
    rfl
  simp [param,argAt,params,Casting.get,nth,E.n,E.second,txt,E.key,eval.eq_1,eval.eq_4,eval.eq_5,
    activeEval,Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply] at h
  exact ne h

end Rule.Friendly.Evidence.Gift
