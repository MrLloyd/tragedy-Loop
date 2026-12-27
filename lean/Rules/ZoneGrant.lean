import Rules.ZoneStock
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant

theorem indexed {m ids act i} (id : ValidId m ids act i) :
    ∃ p ∈ players, ∃ k n, i = ident p k n ∧ 0 < n := by
  rcases id with ⟨p,_,mem,h⟩|⟨p,h,n,eq,pos,_⟩
  · obtain ⟨_,_,_,_,_,eq,pos,_⟩ := base_index h
    exact ⟨p,mem,_,_,eq,pos⟩
  · exact ⟨p,h,_,_,eq,pos⟩

theorem counted {lib s env p xs active m} (pack : Pack m active xs) :
    let ctx := ("发给",V.key "席" p)::("已发",.many .seq entryT xs)::env
    let row := v "本种"
    let select := both ((holder row).eq (v "发给")) ((kindOf row).eq (ownKind (v "发给")))
    eval lib s ctx (keep "本种" (v "已发") entryT select) =
      .ok (.many .seq entryT (xs.filter (fun x => wanted p (key x)))) := by
  dsimp only
  let take := fun x => if wanted p (key x) then [x] else []
  have eq : ∀ vs : List V, vs.filter (fun x => wanted p (key x)) = vs.flatMap take := by
    intro vs
    induction vs with
    | nil => rfl
    | cons a xs ih => cases z : wanted p (key a) <;> simp [List.filter_cons,z,take,ih]
  rw [eq,keep]
  apply flat_rows (encode := id) (xs := xs) (a := entryT)
  · rw [v,eval.eq_2,List.map_id]; rfl
  intro x hx prev
  obtain ⟨i,spot,rfl,_⟩ := pack.2 x hx
  obtain ⟨q,_,k,n,shape,_⟩ := indexed (pack.1.valid _ (List.mem_map_of_mem hx))
  change i = _ at shape
  subst i
  by_cases j : p = "J" <;> by_cases same : q = p <;> by_cases hit : k = granted p <;>
    refine ⟨entryT,?_⟩ <;>
    simp [v,both,holder,kindOf,ownKind,isJ,seat,action,E.first,E.second,E.eq,E.one,E.empty,E.key,E.b,
      eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,List.lookup_cons,need,Bind.bind,Except.bind,
      Unary.apply,Binary.apply,Pure.pure,Except.pure,take,wanted,key,ident,granted,j,same,hit,
      V.ty,entryT,instanceT,Deal.seatT,actionT,placeT,whereT,zoneT,location] at *
  all_goals simp_all

theorem count_eq (p : String) (xs : List V) :
    (xs.filter fun x => wanted p (key x)).length = count p (xs.map key) := by
  rw [count,List.filter_map,List.length_map]; rfl

theorem grant_eval {lib s env p xs active m} (pack : Pack m active xs) :
    eval lib s (("发给",.key "席" p)::("已发",.many .seq entryT xs)::env)
      (dealGrant (v "发给") (v "已发")) = .ok (.many .seq entryT
       [inHands (ident p (granted p) (count p (xs.map key)+1))]) := by
  unfold dealGrant
  have n := counted (lib := lib) (s := s) (env := env) (p := p) pack
  dsimp only at n
  simp only [E.one,inHand,uniqueCard,E.pair,inc,E.size,eval.eq_4,eval.eq_5,n]
  by_cases j : p = "J" <;>
    simp [E.one,inHand,uniqueCard,E.pair,vacant,zone,inc,E.n,E.size,eval.eq_4,eval.eq_5,n,
      ownKind,isJ,action,seat,E.eq,E.key,eval.eq_6,v,eval.eq_2,eval.eq_1,List.lookup_cons,
      need,Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,
      inHands,ident,granted,handValue,V.ty,entryT,instanceT,whereT,zoneT,Deal.seatT,actionT,j,count_eq]

end Rule.Zone
