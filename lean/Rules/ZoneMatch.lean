import Rules.DealSafetyPlaying
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine

def SameIndex (left right : List V) (c z : V) :=
  ∃ i : Nat, left[i]? = some c ∧ right[i]? = some z

theorem SameIndex.parts {left right c z} (r : SameIndex left right c z) : c ∈ left ∧ z ∈ right := by
  obtain ⟨i,a,b⟩ := r
  exact ⟨List.mem_iff_getElem?.mpr ⟨i,a⟩,List.mem_iff_getElem?.mpr ⟨i,b⟩⟩

theorem SameIndex.one {left right a b z} (valid : right.Nodup)
    (r : SameIndex left right a z) (s : SameIndex left right b z) : a = b := by
  obtain ⟨i,u,v⟩ := r
  obtain ⟨j,x,y⟩ := s
  have e := List.getElem?_inj (List.getElem?_eq_some_iff.mp v).choose valid (v.trans y.symm)
  subst j
  exact Option.some.inj (u.symm.trans x)

def Coords (left right ps : List V) :=
  ∀ x ∈ ps, ∃ c z, SameIndex left right c z ∧ x = .pair c z

theorem pair_positions (lib : Library) (s : Snapshot) (left right : List V)
    (same : left.length = right.length) :
    ∃ ps, eval lib s (playEnv left right) pairs = .ok (.many .seq playsT ps) ∧
      Coords left right ps ∧ (∀ c ∈ left, ∃ z, V.pair c z ∈ ps) := by
  let row := fun (i : Nat) => [V.pair (left[i]?.getD (.n 0)) (right[i]?.getD (.n 0))]
  refine ⟨(List.range left.length).flatMap row,?_,?_,?_⟩
  · unfold pairs collect
    apply flat_rows (encode := V.n) (a := .nat)
    · simp [playEnv,play,v,E.first,E.size,eval.eq_2,eval.eq_4,List.lookup_cons,need,
        Bind.bind,Except.bind,Unary.apply]
    intro i hi prev
    have inL : i < left.length := List.mem_range.mp hi
    have inR : i < right.length := same ▸ inL
    refine ⟨(V.pair left[i] right[i]).ty,?_⟩
    simp [playEnv,play,v,E.first,E.second,E.pair,E.one,Casting.get,uniqueCard,seat,action,
      E.key,E.n,pos,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,row,inL,inR]
  · intro x mem
    obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp mem
    have inL : i < left.length := List.mem_range.mp hi
    have inR : i < right.length := same ▸ inL
    exact ⟨left[i],right[i],⟨i,List.getElem?_eq_getElem inL,List.getElem?_eq_getElem inR⟩,
      by simpa [row,inL,inR] using hx⟩

  · intro c hc
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hc
    have inL := (List.getElem?_eq_some_iff.mp hi).choose
    exact ⟨right[i]?.getD (.n 0),List.mem_flatMap.mpr ⟨i,List.mem_range.mpr inL,by simp [row,hi]⟩⟩

def Sent (left right : List V) (id old dst : V) :=
  (dst = old ∧ id ∉ left) ∨ ∃ z, SameIndex left right id z ∧ dst = location "暗置" (.just z)

theorem sent_fold {lib s env ps left right id old current dst}
    (pairs : Coords left right ps) (prior : (current = old ∧ (id ∈ left → ∃ z, V.pair id z ∈ ps)) ∨
      ∃ z, SameIndex left right id z ∧ current = location "暗置" (.just z))
    (run : ps.foldlM (fun prev x => eval lib s
      (("所放",x)::("牌区",prev)::("待放",.pair id old)::env) updateExpr) current = .ok dst) :
    Sent left right id old dst := by
  induction ps generalizing current with
  | nil =>
    cases run
    rcases prior with ⟨rfl,h⟩|p
    · exact .inl ⟨rfl,fun a => by obtain ⟨_,ha⟩ := h a; contradiction⟩
    exact .inr p
  | cons p ps ih =>
    obtain ⟨c,z,pt,rfl⟩ := pairs p (by simp)
    rw [List.foldlM_cons] at run
    obtain ⟨value,one,more⟩ := ok_bind run
    apply ih (fun x hx => pairs _ (List.mem_cons_of_mem _ hx)) _ more
    simp [updateExpr,v,E.first,E.second,E.pair,E.key,E.eq,hidden,zone,eval.eq_1,
      eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,List.lookup_cons,need,Bind.bind,Except.bind,
      Pure.pure,Except.pure,Unary.apply,Binary.apply] at one
    split at one
    · rename_i e
      cases e
      cases one
      exact .inr ⟨z,pt,rfl⟩
    · rename_i diff
      cases one
      rcases prior with ⟨rfl,h⟩ | p
      · left
        refine ⟨rfl,fun a => ?_⟩
        obtain ⟨v,hv⟩ := h a
        exact ⟨v,(List.mem_cons.mp hv).resolve_left (fun eq => diff (V.pair.inj eq.symm).1)⟩
      exact .inr p

def SentRow (left right : List V) (a b : V) :=
  ∃ id old dst, a = .pair id old ∧ b = .pair id dst ∧ Sent left right id old dst

theorem exact_row {lib s left right xs result}
    (layout : Holds s xs) (same : left.length = right.length)
    (run : eval lib s (playEnv left right) placeZones = .ok (.many .seq entryT result)) :
    Along (SentRow left right) (xs.map Token.value) result := by
  obtain ⟨ps,pairRun,pairOk,includes⟩ := pair_positions lib s left right same
  rw [placeZones,eval.eq_7,pairRun] at run
  obtain ⟨_,h,run⟩ := ok_bind run
  cases h
  apply collected run (field_now layout)
  intro x member vs y h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp member
  rw [E.pair,eval.eq_5] at h
  obtain ⟨id,oldId,h⟩ := ok_bind h
  simp [v,E.first,Token.value,eval.eq_2,eval.eq_4,List.lookup_cons,need,
    Bind.bind,Except.bind,Unary.apply] at oldId
  subst id
  obtain ⟨dst,updated,built⟩ := ok_bind h
  cases built
  refine ⟨a.id,_,dst,rfl,rfl,?_⟩
  rw [eval.eq_8] at updated
  obtain ⟨src,hit,updated⟩ := ok_bind updated
  simp [v,eval.eq_2,List.lookup_cons,need] at hit
  subst src
  obtain ⟨prev,hprev,folded⟩ := ok_bind updated
  simp [v,E.second,Token.value,eval.eq_2,eval.eq_4,List.lookup_cons,need,
    Bind.bind,Except.bind,Unary.apply] at hprev
  subst prev
  exact sent_fold pairOk (.inl ⟨rfl,includes _⟩) folded

end Rule.Zone
