import Inverse.RecoverCoverRaw
namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence
open CastingPlan

set_option maxRecDepth 13000
set_option maxHeartbeats 1800000

variable {r : Row} {cards raw : List V} {ns : List String} {p : Plan} {m : String}


theorem same_name {a b : V} (nd : (cards.map cardName).Nodup)
    (ha : a ∈ cards) (hb : b ∈ cards) (h : cardName a = cardName b) : a = b := by
  have R := List.pairwise_map.mp nd
  exact List.Pairwise.forall_of_forall_of_flip
    (R := fun x y => cardName x = cardName y → x = y)
    (fun _ _ _ => rfl) (R.imp fun neq e => (neq e).elim)
    (R.imp fun neq e => (neq e.symm).elim) ha hb h

theorem read_plain {face src : V} (good : Typed face faceT)
    (dec : readSlot (.pair face src) = .ok civilian) : face = plainRole := by
  obtain ⟨_,b,rfl,fk,bk⟩ := typed_pair good
  obtain ⟨n,rfl⟩ := typed_key fk
  rcases typed_opt bk with rfl|⟨_,rfl,key⟩
  · cases src <;> try contradiction
    rename_i knd t ss
    cases knd <;> try contradiction
    simp only [readSlot] at dec
    obtain ⟨_,mk,next⟩ := ok_bind dec
    obtain ⟨_,_,out⟩ := ok_bind next
    cases out
    rfl
  · obtain ⟨k,rfl⟩ := typed_key key
    cases src <;> try contradiction
    rename_i knd t ss
    cases knd <;> try contradiction
    simp only [readSlot] at dec
    obtain ⟨_,mk,next⟩ := ok_bind dec
    cases mk
    obtain ⟨_,_,out⟩ := ok_bind next
    cases out

theorem normal_plain {row : V} (valid : Valid r)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (ev : eval allocLib (validView r) locals slots = .ok (.many .seq slotT raw))
    (mem : row ∈ cards) (st : standard (cardName row) = true)
    (a : Assigned r raw row civilian) : Plain cards (cardName row) := by
  have ok := allocation_each valid read ev _ mem
  have test := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
  have good := (legal_roster valid read).2 _ mem
  rw [Death.eval_cond (is_standard good r raw (.b true)),st,if_pos rfl] at test
  obtain ⟨_,_,rfl,kt,rest⟩ := typed_pair good
  obtain ⟨n,rfl⟩ := typed_key kt
  obtain ⟨_,u,rfl,ft,_⟩ := typed_pair rest
  rcases typed_opt ft with rfl | ⟨f,rfl,ft'⟩
  · simp [present,assignedCard,castFace,v,E.first,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,cardEnv,
      need,Unary.apply,Bind.bind,Except.bind] at test
  obtain ⟨prev,h⟩ := a
  have value : eval allocLib (validView r)
      (cardEnv raw (.pair (.key "卡" n) (.pair (.just f) u)) prev) assignedFace = .ok f := by
    simp [assignedFace,faceOf,Casting.get,castFace,assignedCard,v,E.first,E.second,
      common,single,role,E.key,E.pair,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,
      cardEnv,need,Unary.apply,Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have eq : f = plainRole := by
    rcases h with ⟨eq,_⟩ | ⟨face,src,hf,_,_,dec⟩
    · obtain ⟨_,left,right⟩ := equal_values eq
      rw [value] at left
      cases left
      simpa [common,single,role,E.key,E.pair,plainRole,eval.eq_1,eval.eq_5,
        Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure,eq_comm] using right
    · rw [value] at hf
      cases hf
      exact read_plain ft' dec
  subst f
  exact ⟨u,mem⟩

theorem plain_standard {n : String} (valid : Valid r) (plan : FromRow r m p)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (order : (cards.map cardName).Perm ns)
    (ev : eval allocLib (validView r) locals slots = .ok (.many .seq slotT raw))
    (plain : Plain cards n) : standard n = true := by
  obtain ⟨u,mem⟩ := plain
  have has : n ∈ ns := order.mem_iff.mp (List.mem_map.mpr ⟨_,mem,rfl⟩)
  have nd := order.symm.nodup (legal_nodup valid read order)
  simp only [standard,Bool.and_eq_true,bne_iff_ne]
  constructor
  · rintro rfl
    have ok := allocation_each valid read ev _ mem
    have test := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
    rw [Death.eval_cond (is_standard ((legal_roster valid read).2 _ mem) r raw (.b true)),
      if_neg (by simp [cardName,standard])] at test
    have mimic : eval allocLib (validView r)
        (cardEnv raw (.pair (.key "卡" "模仿犯") (.pair (.just plainRole) u)) (.b true))
        (assignedCard.first.eq (Casting.card "模仿犯")) = .ok (.b true) := by
      simp [assignedCard,v,E.first,eval.eq_2,eval.eq_4,cardEnv,List.lookup_cons,Rule.need,
        E.eq,Casting.card,E.key,eval.eq_1,eval.eq_5,Unary.apply,Binary.apply,Bind.bind,
        Except.bind,Pure.pure,Except.pure]
    rw [specialCheck,Death.eval_cond mimic,if_pos rfl] at test
    have not := (checked_both test).1
    simp [no,present,assignedCard,castFace,v,E.first,E.second,eval.eq_2,eval.eq_4,
      List.lookup_cons,cardEnv,need,Unary.apply,Bind.bind,Except.bind] at not
  · rintro rfl
    obtain ⟨k,hk,row,hm,key,_,_,direct,_⟩ := outside_role valid plan read order has
    have h := same_name nd hm mem key
    subst row
    simp [assignedFace,faceOf,Casting.get,castFace,assignedCard,v,E.first,E.second,plainRole,
      common,single,role,E.key,E.pair,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,
      cardEnv,need,Unary.apply,Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure] at direct
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := plan
    subst k
    simp [PlanCoverage.candidate,PlanCoverage.outside] at hk

theorem free_iff {ss : List Slot} (valid : Valid r) (plan : FromRow r m p)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (order : (cards.map cardName).Perm ns)
    (alloc : Allocated r cards ns p ss) (n : String) :
    n ∈ freeCards ((CastingPlan.ordinary ns).zip ss) ↔ Plain cards n := by
  obtain ⟨raw,ev,_,tr,len⟩ := alloc
  have fst := List.map_fst_zip (Nat.le_of_eq len)
  have nd := order.symm.nodup (legal_nodup valid read order)
  constructor
  · intro hn
    obtain ⟨⟨k,s⟩,h,rfl⟩ := List.mem_map.mp hn
    obtain ⟨pair,eq⟩ := List.mem_filter.mp h
    obtain ⟨row,mem,key,slot⟩ := tr _ pair
    have hm : k ∈ CastingPlan.ordinary ns := by
      rw [← fst]
      exact List.mem_map.mpr ⟨_,pair,rfl⟩
    have st : standard k = true := (List.mem_filter.mp hm).2
    have he : s = civilian := beq_iff_eq.mp eq
    subst s
    change cardName row = k at key
    subst k
    exact normal_plain valid read ev mem st slot
  · intro hp
    have st := plain_standard valid plan read order ev hp
    obtain ⟨u,mem⟩ := hp
    have has : n ∈ ns := order.mem_iff.mp (List.mem_map.mpr ⟨_,mem,rfl⟩)
    have norm : n ∈ CastingPlan.ordinary ns := List.mem_filter.mpr ⟨has,st⟩
    rw [← fst] at norm
    obtain ⟨⟨k,s⟩,pair,e⟩ := List.mem_map.mp norm
    change k = n at e
    subst k
    obtain ⟨row,hm,key,slot⟩ := tr _ pair
    have h := same_name nd hm mem key
    subst row
    refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨pair,?_⟩,rfl⟩
    obtain ⟨prev,h⟩ := slot
    rcases h with ⟨_,eq⟩|⟨_,_,_,_,bad,_⟩
    · exact beq_iff_eq.mpr eq
    · simp [assignedFace,faceOf,Casting.get,castFace,assignedCard,v,E.first,E.second,plainRole,
        common,single,role,E.key,E.pair,E.eq,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,
        cardEnv,need,Unary.apply,Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure] at bad

end Inverse.RecoverPlan
