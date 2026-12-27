import Rules.DealSafetyDaily
import Space.SafetyWrite

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost Machine

theorem target_type {s xs lib p places t} (layout : Holds s xs)
    (result : eval lib s (ownEnv p) (targets (v "原主")) = .ok (.many .seq t places)) :
    t = placeT := by
  unfold targets at result
  rw [eval.eq_7,used_rows layout lib p] at result
  obtain ⟨_,e,k⟩ := ok_bind result
  cases e
  have copy := k
  rw [keep,flat,eval.eq_8] at k
  obtain ⟨_,h,_⟩ := ok_bind k
  obtain ⟨_,rfl⟩ := board_prefix h
  have eq := clean_targets h
  rw [copy] at eq
  cases eq
  rfl

def inputRows (left right : List V) : Row :=
  [("左列",.many .seq instanceT left),("右列",.many .seq placeT right)]

theorem chosen_inputs {lib snap env who owner xs mode dom binding row}
    (links : PlacementLinks lib) (held : Holds snap xs)
    (chosen : eval lib snap env who = .ok (.key "席" owner))
    (offered : bindOffer lib snap env (.matchRows (.one .seq who) (.call "G6.张数" who)
      (.call "G6.手牌" who) (.call "G6.落点" who)) = .ok (mode,dom,binding))
    (valid : row ∈ dom.enumerate) :
    ∃ left right, bindValues binding row = .ok (inputRows left right) ∧ left ⊆ Cards xs owner ∧
      left.length = right.length ∧ (owner ≠ "J" → right.length = 1) := by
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
  obtain ⟨rl,_,_⟩ := (mem_injections m _ _ (nodup_uniq _)).mp items
  refine ⟨left,right,?_,fun x h => (mem_uniq ..).mp (sub.subset h),ll.trans rl.symm,?_⟩
  · rw [←ll]
    simp [bindValues,inputRows]
  · intro ne
    simp [rl,eq,ne]

def PlaceLinks (lib : Library) :=
  PlacementLinks lib ∧ Linked lib "G6.暗置" "放置" placeZones

theorem placed_value {p s n l u left right}
    (exec : execute p s n l = .ok u) (bound : bindValues n.binding l.values = .ok (inputRows left right))
    (linked : Linked p.library "G6.暗置" "放置" placeZones)
    (pre : n.node.effect.pre = [])
    (patch : ("zones",E.call "G6.暗置" Round.played) ∈ n.node.effect.patch) :
    ∃ lib value, eval lib (restrict p.schema n.node.point (snapshot s)) (playEnv left right)
      placeZones = .ok value ∧ u.now.lookup "zones" = some value := by
  obtain ⟨v,e,lookup⟩ := simple_lookup exec bound pre patch
  have arg : eval p.library (restrict p.schema n.node.point (snapshot s))
      (inputRows left right ++ n.env) Round.played = .ok (.pair (.many .seq instanceT left)
        (.many .seq placeT right)) := by
    simp [inputRows,Round.played,Casting.v,E.pair,eval.eq_2,eval.eq_5,List.lookup_cons,need,
      Bind.bind,Except.bind,Binary.apply]
  obtain ⟨lib,actual⟩ := applied linked arg
  exact ⟨lib,v,actual.symm.trans e,lookup⟩

end Rule.Deal.Evidence
