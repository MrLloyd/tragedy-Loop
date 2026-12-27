import Rules.ZoneCarry
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant

theorem back_row {s env lib one once hope shown old value dst i}
    (prior : eval lib s env old = .ok value)
    (run : eval lib s env (recovery one once hope shown old) = .ok dst) :
    putBack (.pair i value) (.pair i dst) := by
  have emptySlot {z : String} (ok : z ∈ ["手中","库存","已用","除外"])
      (e : eval lib s env (vacant z) = .ok dst) : putBack (.pair i value) (.pair i dst) := by
    have eq : eval lib s env (vacant z) = .ok (location z (.null placeT)) := by
      rw [vacant,E.pair,eval.eq_5,zone,E.key,eval.eq_1,eval.eq_1]
      rfl
    rw [eq] at e
    cases e
    exact .inr ⟨rfl,_,_,rfl,ok⟩
  rw [recovery,eval.eq_6] at run
  obtain ⟨_,_,h⟩ := ok_bind run
  split at h <;> try contradiction
  split at h
  · exact emptySlot (by simp) h
  rw [eval.eq_6] at h
  obtain ⟨_,_,h⟩ := ok_bind h
  split at h <;> try contradiction
  split at h
  · rw [eval.eq_6] at h
    obtain ⟨_,_,h⟩ := ok_bind h
    split at h <;> try contradiction
    split at h <;> exact emptySlot (by simp) h
  · exact .inl (congrArg (V.pair i) (Except.ok.inj (prior.symm.trans h)))

theorem return_along {lib s env xs ys} (layout : Holds s xs)
    (run : eval lib s env returnZones = .ok (.many .seq entryT ys)) :
    Along putBack (xs.map Token.value) ys := by
  rw [returnZones,eval.eq_7] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  rw [eval.eq_7] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  apply collected run (field_now layout)
  intro x mem vs y step
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  rw [E.pair,eval.eq_5] at step
  obtain ⟨i,lookup,step⟩ := ok_bind step
  simp [v,E.first,Token.value,eval.eq_2,eval.eq_4,List.lookup_cons,need,
    Bind.bind,Except.bind,Unary.apply] at lookup
  subst i
  obtain ⟨dst,recovered,h⟩ := ok_bind step
  cases h
  apply back_row _ recovered
  simp [v,E.second,Token.value,eval.eq_2,eval.eq_4,List.lookup_cons,need,
    Bind.bind,Except.bind,Unary.apply]

theorem grant_row {p : String} (hp : p ∈ players) :
    ∃ limit b, issuedRow (ownerSide p) (granted p) limit b "授予" ∈ actionRows := by
  by_cases j : p = "J"
  · subst p
    exact ⟨1,true,List.mem_iff_getElem?.mpr ⟨15,rfl⟩⟩
  · simp only [ownerSide,granted,if_neg j]
    exact ⟨1,false,List.mem_iff_getElem?.mpr ⟨4,rfl⟩⟩

theorem authorized {r : Row} {m ids active i} (mode : r.lookup "m" = some m)
    (legal : ValidId m ids active i) :
    ∃ p k n, i = ident p k n ∧ V.key "席" p ∈ Invariant.seats ∧ 0 < n ∧
      cardKind r (.key "席" p) k n := by
  have seatOK {p} (h : p ∈ players) : V.key "席" p ∈ Invariant.seats := by
    simp [players] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp [Invariant.seats]
  have sideOK (p : String) : (if V.key "席" p = .key "席" "J" then "J" else "H") = ownerSide p := by
    simp [ownerSide]
  rcases legal with ⟨p,_,hp,base⟩|⟨p,hp,n,rfl,pos,_⟩
  · obtain ⟨k,n,l,b,g,rfl,pos,bound,_,hit,ex⟩ := base_index base
    refine ⟨p,k,n,rfl,seatOK hp,pos,?_⟩
    unfold cardKind
    rw [sideOK]
    exact ⟨l,b,g,hit,.inr bound,fun q => mode.trans (congrArg some (beq_iff_eq.mp (ex q)))⟩
  · obtain ⟨l,b,hit⟩ := grant_row hp
    refine ⟨p,granted p,n,rfl,seatOK hp,pos,?_⟩
    unfold cardKind
    rw [sideOK]
    exact ⟨l,b,"授予",hit,.inl rfl,by simp⟩

end Rule.Zone
