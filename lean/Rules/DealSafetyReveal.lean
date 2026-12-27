import Rules.DealSafetyTurn

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Cost

def Visible (x : V) :=
  ∀ id whereAt, x ≠ V.pair id (location "暗置" whereAt)

def Revealed (x y : V) :=
  Visible y ∧ ∀ id,
    (x = .pair id handValue → y = .pair id handValue) ∧
    (∀ target, x = .pair id (location "暗置" (.just target)) →
      y = .pair id (location "明置" (.just target)))

theorem reveal_rows {lib s env xs ys} (layout : Holds s xs)
    (run : eval lib s env reveal = .ok (.many .seq entryT ys)) :
    Along Revealed (xs.map Token.value) ys := by
  unfold reveal at run
  apply collected run (field_now layout)
  intro x mem _ y step
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  simp [v,zoneName,E.first,E.second,E.key,E.eq,zone,E.pair,Token.value,eval.eq_1,eval.eq_2,
    eval.eq_4,eval.eq_5,eval.eq_6,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,
    Except.pure,Binary.apply,Unary.apply] at step
  split at step <;> cases step <;>
    simp [Revealed,Visible,location,handValue,Token.value, *] <;> grind

theorem ready_after_reveal {xs : List Token} {ys owner}
    (along : Along Revealed (xs.map Token.value) ys) (preserved : Intact xs owner) :
    BeforeReturn ys owner := by
  intro id key
  rcases preserved id key with inHand|⟨z,hidden⟩
  · obtain ⟨y,mem,_,ok⟩ := along.forward _ inHand
    exact .inl ((ok id).1 rfl ▸ mem)
  · obtain ⟨y,mem,_,ok⟩ := along.forward _ hidden
    exact .inr ⟨_,(ok id).2 z rfl ▸ mem⟩

theorem revealed_clean {xs ys} (along : Along Revealed xs ys) :
    ∀ y ∈ ys, Visible y := by
  intro y hy
  obtain ⟨_,_,clean,_⟩ := along.backward y hy
  exact clean

theorem no_occupied {xs : List Token} (clean : ∀ x ∈ xs.map Token.value, Visible x) :
    Occupied xs = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z mem
  obtain ⟨a,h,hit⟩ := List.mem_flatMap.mp mem
  unfold Token.occupied at hit
  split at hit <;> try contradiction
  rename_i ok
  apply clean _ (List.mem_map.mpr ⟨a,h,rfl⟩) a.id a.location
  simp [Token.value,location,ok.1]

theorem recovery_visible {s env lib one once hope shown old value dst}
    (prior : eval lib s env old = .ok value)
    (clean : ∀ z, value ≠ location "暗置" z)
    (run : eval lib s env (recovery one once hope shown old) = .ok dst) :
    ∀ z, dst ≠ location "暗置" z := by
  intro z bad
  subst dst
  rw [recovery,eval.eq_6] at run
  obtain ⟨_,_,h⟩ := ok_bind run
  split at h <;> try contradiction
  split at h
  · simp [vacant,zone,E.key,E.pair,eval.eq_1,eval.eq_5,Bind.bind,Except.bind,Pure.pure,
      Except.pure,Binary.apply,location] at h
  · rw [eval.eq_6] at h
    obtain ⟨_,_,h⟩ := ok_bind h
    split at h <;> try contradiction
    split at h
    · rw [eval.eq_6] at h
      obtain ⟨_,_,h⟩ := ok_bind h
      split at h <;> try contradiction
      split at h <;> simp [vacant,zone,E.key,E.pair,eval.eq_1,eval.eq_5,Bind.bind,
        Except.bind,Pure.pure,Except.pure,Binary.apply,location] at h
    · exact clean z (Except.ok.inj (prior.symm.trans h))

theorem recover_clean {lib s env xs ys} (layout : Holds s xs)
    (clean : ∀ x ∈ xs.map Token.value, Visible x)
    (run : eval lib s env returnZones = .ok (.many .seq entryT ys)) :
    ∀ y ∈ ys, Visible y := by
  rw [returnZones,eval.eq_7] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  rw [eval.eq_7] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  have aligned : Along (fun _ y => Visible y) (xs.map Token.value) ys := by
    apply collected run (field_now layout)
    intro x mem vs y step
    obtain ⟨a,_,eq⟩ := List.mem_map.mp mem
    subst x
    rw [E.pair,eval.eq_5] at step
    obtain ⟨id,_,step⟩ := ok_bind step
    obtain ⟨dst,recovered,h⟩ := ok_bind step
    cases h
    intro j whereAt same
    have oldClean : ∀ z, V.pair (.key "牌区" a.spot) a.location ≠ location "暗置" z := by
      intro z bad
      exact clean _ mem a.id z (congrArg (V.pair a.id) bad)
    apply recovery_visible _ oldClean recovered whereAt (V.pair.inj same).2
    simp [v,E.second,Token.value,eval.eq_2,eval.eq_4,List.lookup_cons,need,
      Bind.bind,Except.bind,Unary.apply]
  intro y hy
  obtain ⟨_,_,ok⟩ := aligned.backward y hy
  exact ok

end Rule.Deal.Evidence
