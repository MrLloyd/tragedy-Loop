import Rules.DealSafetyPlaying
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine

theorem excludes {s xs lib p places t} (layout : Holds s xs)
    (result : eval lib s (ownEnv p) (targets (v "原主")) = .ok (.many .seq t places)) :
    ∀ z ∈ places, z ∉ used p xs := by
  unfold targets at result
  rw [eval.eq_7,used_rows layout lib p] at result
  obtain ⟨z,e,k⟩ := ok_bind result
  cases e
  have copy := k
  rw [keep,flat,eval.eq_8] at k
  obtain ⟨val,h,_⟩ := ok_bind k
  obtain ⟨more,rfl⟩ := board_prefix h
  have eq := clean_targets h
  rw [copy] at eq
  cases eq
  intro x hx
  obtain ⟨a,_,test⟩ := List.mem_flatMap.mp hx
  by_cases mem : a ∈ used p xs
  · simp [unblocked,mem] at test
  · simp [unblocked,mem] at test
    exact test.symm ▸ mem

structure Choice (xs : List Token) (p : String) (left right places : List V) : Prop where
  cards : left ⊆ Cards xs p
  fresh : left.Nodup
  unique : right.Nodup
  valid : right ⊆ places
  excludes : ∀ z ∈ right, z ∉ used p xs
  same : left.length = right.length
  positive : 0 < left.length

theorem chosen_full {lib snap env who owner xs mode dom binding row}
    (links : PlacementLinks lib) (held : Holds snap xs)
    (chosen : eval lib snap env who = .ok (.key "席" owner))
    (offered : bindOffer lib snap env (.matchRows (.one .seq who) (.call "G6.张数" who)
      (.call "G6.手牌" who) (.call "G6.落点" who)) = .ok (mode,dom,binding))
    (valid : row ∈ dom.enumerate) :
    ∃ left right places, bindValues binding row = .ok (inputRows left right) ∧
      eval lib snap env (.call "G6.落点" who) = .ok (.many .seq placeT places) ∧
      Choice xs owner left right places := by
  obtain ⟨lh,handEq⟩ := applied links.1 chosen
  obtain ⟨lp,targetEq⟩ := applied links.2.1 chosen
  obtain ⟨lm,sizeEq⟩ := applied links.2.2 chosen
  rw [bindOffer] at offered
  obtain ⟨_,_,k⟩ := ok_bind offered
  obtain ⟨_,_,k⟩ := ok_bind k
  obtain ⟨_,size,h⟩ := ok_bind k
  split at h <;> try contradiction
  rename_i m
  obtain ⟨_,a,h⟩ := ok_bind h
  split at h <;> try contradiction
  obtain ⟨_,b,h⟩ := ok_bind h
  split at h <;> try contradiction
  rename_i t places
  cases h
  obtain ⟨key,eq⟩ := width (p := owner) (sizeEq.symm.trans size)
  have handResult := hand_rows held lh owner
  rw [←handEq,a] at handResult
  cases handResult
  have ty := target_type held (p := owner) (targetEq.symm.trans b)
  subst t
  rw [Domain.enumerate] at valid
  obtain ⟨left,cards,prod⟩ := List.mem_flatMap.mp valid
  obtain ⟨right,items,rfl⟩ := List.mem_map.mp prod
  obtain ⟨ll,sub⟩ := (mem_selections m _ _).mp cards
  obtain ⟨rl,nd,allowed⟩ := (mem_injections m _ _ (nodup_uniq _)).mp items
  have ok : right ⊆ places := fun x hx => (mem_uniq ..).mp (allowed hx)
  refine ⟨left,right,places,?_,b,fun x h => (mem_uniq ..).mp (sub.subset h),
    sub.nodup (nodup_uniq _),nd,ok,?_,ll.trans rl.symm,?_⟩
  · rw [←ll]
    simp [bindValues,inputRows]
  · exact fun z h => excludes held (p := owner) (targetEq.symm.trans b) z (ok h)
  · rw [ll,eq]; split <;> decide

end Rule.Zone
