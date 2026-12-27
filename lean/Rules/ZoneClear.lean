import Rules.ZoneSpread
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant Round

theorem after_shown {lib s env one once hope x i z}
    (run : eval lib s (("回收牌",x)::env)
      (recovery one once hope ((zoneName (v "回收牌")).eq (zone "明置")) (v "回收牌").second) =
      .ok (location "明置" (.just z))) (eq : x = Token.value i) : False := by
  subst x
  have miss {a : String}
      (e : eval lib s (("回收牌",i.value)::env) (vacant a) = .ok (location "明置" (.just z))) : False := by
    rw [vacant,E.pair,eval.eq_5,zone,E.key,eval.eq_1,eval.eq_1] at e
    cases e
  rw [recovery,eval.eq_6] at run
  obtain ⟨_,_,h⟩ := ok_bind run
  split at h <;> try contradiction
  split at h
  · exact miss h
  rw [eval.eq_6] at h
  obtain ⟨_,shown,h⟩ := ok_bind h
  split at h <;> try contradiction
  split at h
  · rw [eval.eq_6] at h
    obtain ⟨_,_,h⟩ := ok_bind h
    split at h <;> try contradiction
    split at h <;> exact miss h
  rename_i no
  have spot : i.spot = "明置" := by
    simp [v,E.second,Token.value,eval.eq_2,eval.eq_4,List.lookup_cons,need,
      Bind.bind,Except.bind,Unary.apply,location] at h
    exact h.1
  simp [spot,v,E.second,E.first,E.eq,zoneName,zone,E.key,Token.value,eval.eq_1,
    eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,need,Bind.bind,Except.bind,
    Unary.apply,Binary.apply,Pure.pure,Except.pure] at shown
  exact no shown

theorem no_shown {lib s env xs ys} (layout : Holds s xs)
    (run : eval lib s env returnZones = .ok (.many .seq entryT ys)) :
    ∀ i z, flatCard i z "明置" ∉ ys := by
  rw [returnZones,eval.eq_7] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  rw [eval.eq_7] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  have aligned : Along (fun _ y => ∀ i z, y ≠ flatCard i z "明置") (xs.map Token.value) ys := by
    apply collected run (field_now layout)
    intro x mem vs y step
    obtain ⟨a,_,eq⟩ := List.mem_map.mp mem
    rw [E.pair,eval.eq_5] at step
    obtain ⟨id,_,step⟩ := ok_bind step
    obtain ⟨dst,recovered,h⟩ := ok_bind step
    cases h
    intro j z same
    unfold flatCard at same; cases same
    exact after_shown recovered eq.symm
  intro i z h
  obtain ⟨_,_,ok⟩ := aligned.backward _ h
  exact ok i z rfl

theorem clear_after {lib s env xs ys} (layout : Holds s xs)
    (clean : ∀ x ∈ xs.map Token.value, Visible x)
    (good : ∀ x ∈ ys, physical x)
    (run : eval lib s env returnZones = .ok (.many .seq entryT ys)) : Clear ys := by
  apply vacant_is_clear
  intro x hx
  rcases good x hx with a|⟨i,z,rfl⟩|⟨i,z,rfl⟩
  · exact a
  · exact False.elim (recover_clean layout clean run _ hx i _ rfl)
  · exact False.elim (no_shown layout run i z hx)

end Rule.Zone
