import Rules.FriendlyRequestsTerms

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


theorem belongs {s q out l u xs}
    (scope : Scope s.now) (read : s.now.lookup "tokens" = some (cells xs))
    (run : eval offersLib s [("使用者及内调",q)] offered = .ok out) (has : Has (.pair l u) out) :
    Approved (Invariant.entities s.now) xs u := by
  obtain ⟨o⟩ := from_offer run has
  apply from_origin scope read o
  unfold offered at run
  obtain ⟨a,_,_,_,src,member,e1,m1⟩ := unpack run has
  have live := in_play ⟨_,_,rfl,rfl,rfl⟩ scope src member
  rw [eval.eq_7] at e1
  obtain ⟨_,_,e1⟩ := ok_bind e1
  obtain ⟨_,_,_,_,_,_,e2,m2⟩ := unpack e1 m1
  rw [eval.eq_7] at e2
  obtain ⟨_,_,e2⟩ := ok_bind e2
  obtain ⟨_,next⟩ := yes_branch e2 m2
  obtain ⟨_,_,_,_,_,_,e3,m3⟩ := unpack next m2
  obtain ⟨_,_,_,_,_,_,e4,m4⟩ := unpack e3 m3
  rw [collect] at e4
  obtain ⟨_,_,_,_,_,_,e5,m5⟩ := unpack e4 m4
  obtain ⟨label,data,eq,_,info⟩ := joined (one_value e5 m5)
  cases eq
  rw [o.value] at info
  obtain ⟨_,_,same,key,_⟩ := joined info
  obtain ⟨_,_,tag,who,_⟩ := joined key
  rw [v,eval.eq_2] at who
  cases who
  have first := (V.pair.inj ((V.pair.inj same).1.trans tag)).1
  rw [first];exact live

theorem empty_approved {s env lib u es xs}
    (ev : eval lib s env emptyUse = .ok u) : Approved es xs u := by
  simp only [emptyUse,card,area,txt,args0,E.empty,E.key,E.pair,E.n,eval.eq_1,eval.eq_5] at ev
  cases ev
  rintro ⟨n,i⟩ _ _ _ eq
  simp only [holder,V.pair.injEq,V.n.injEq,V.key.injEq,true_and] at eq
  obtain ⟨⟨rfl,rfl⟩,_,_,rfl⟩ := eq
  exact ⟨fun h => False.elim ((by decide : ("",0) ∉ recipients) h),by simp,by simp,by simp⟩

theorem approved_lookup {s env q label result xs}
    (scope : Scope s.now) (read : s.now.lookup "tokens" = some (cells xs))
    (run : eval program.library s env (declaredUse q label) = .ok result) :
    Approved (Invariant.entities s.now) xs result := by
  rw [declaredUse,Deal.lookup,eval.eq_8] at run
  obtain ⟨table,source,rest⟩ := ok_bind run
  obtain ⟨input,query,raw⟩ := extracted offer_site source
  split at rest <;> try contradiction
  obtain ⟨_,start,rest⟩ := ok_bind rest
  refine Agree.accumulates (Approved (Invariant.entities s.now) xs) (empty_approved start) rest ?_
  intro a x b hx ih e
  rcases Event.Bound.cond_result e with hit|prior
  · rw [E.second,eval.eq_4] at hit
    obtain ⟨r,value,stored⟩ := ok_bind hit
    rw [v,eval.eq_2] at value
    cases value
    cases x <;> try contradiction
    cases stored
    exact belongs scope read raw ⟨_,_,_,rfl,hx⟩
  · rw [v,eval.eq_2] at prior
    cases prior
    exact ih

theorem extract_approved {lib s env xs}
    (valid : Gift.Valid s (Approved (Invariant.entities s.now) xs))
    (full : Complete program.schema (snapshot s)) :
    ∃ (k : Key) (z post ps : V),
      eval lib (atPoint s 202) env active = .ok ((holder k).pair (z.pair (post.pair ps))) ∧
      Legal (Invariant.entities s.now) xs k ps := by
  have access : grant program.schema 202 .now "activeUse" = some (.opt useT) := by decide +kernel
  obtain ⟨_,seen,t⟩ := state_read full access
  have initial : eval lib (atPoint s 202) env emptyUse = .ok
      ((holder ("",0)).pair ((V.key "区域" "").pair ((word "").pair (data [])))) := by
    simp only [emptyUse,card,area,txt,args0,E.empty,E.key,E.pair,E.n,eval.eq_1,eval.eq_5];rfl
  rcases typed_opt t with rfl|⟨x,rfl,typ⟩
  · refine ⟨("",0),.key "区域" "",word "",data [],?_,empty_approved initial _ _ _ _ rfl⟩
    rw [active,Casting.get,eval.eq_5,field_now ((visible_lookup access _).trans seen),initial]; rfl
  · obtain ⟨key,tuple,rfl,tag,time⟩ := typed_pair typ
    obtain ⟨who,i,rfl,a,b⟩ := typed_pair tag
    obtain ⟨name,rfl⟩ := typed_key a
    obtain ⟨num,rfl⟩ := typed_nat b
    obtain ⟨z,args,rfl,_,tail⟩ := typed_pair time
    obtain ⟨post,ps,rfl,_,_⟩ := typed_pair tail
    refine ⟨(name,num),z,post,ps,?_,valid _ seen _ _ _ _ rfl⟩
    rw [active,Casting.get,eval.eq_5,field_now ((visible_lookup access _).trans seen),initial]; rfl

end Rule.Ledger.Friend
