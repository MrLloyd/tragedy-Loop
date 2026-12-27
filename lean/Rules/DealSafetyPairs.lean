import Rules.DealSafetyCollect

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Cost

def playEnv (left right : List V) : Row :=
  [("放置",.pair (.many .seq instanceT left) (.many .seq placeT right))]

def PairsFrom (left right ps : List V) :=
  ∀ x ∈ ps, ∃ c ∈ left, ∃ z ∈ right, x = .pair c z

theorem selected_pairs (lib : Library) (s : Snapshot) (left right : List V)
    (same : left.length = right.length) :
    ∃ ps, eval lib s (playEnv left right) pairs = .ok (.many .seq playsT ps) ∧
      PairsFrom left right ps := by
  let row := fun (i : Nat) => [V.pair (left[i]?.getD (.n 0)) (right[i]?.getD (.n 0))]
  refine ⟨(List.range left.length).flatMap row,?_,?_⟩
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
    exact ⟨left[i],List.getElem_mem _,right[i],List.getElem_mem _,by simpa [row,inL,inR] using hx⟩

def Moved (left right : List V) (id old dst : V) :=
  dst = old ∨ id ∈ left ∧ ∃ z ∈ right, dst = location "暗置" (.just z)

def updateExpr : E :=
  let placed := v "所放"
  let row := v "待放"
  .cond (placed.first.eq row.first) (hidden placed.second) (v "牌区")

theorem movement {lib s env ps left right id old current dst}
    (pairs : PairsFrom left right ps) (prior : Moved left right id old current)
    (run : ps.foldlM (fun prev x => eval lib s
      (("所放",x)::("牌区",prev)::("待放",.pair id old)::env) updateExpr) current = .ok dst) :
    Moved left right id old dst := by
  induction ps generalizing current with
  | nil => cases run; exact prior
  | cons p ps ih =>
    obtain ⟨c,hc,z,hz,rfl⟩ := pairs p (by simp)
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
      exact .inr ⟨hc,z,hz,rfl⟩
    · cases one
      exact prior

def ActionMove (left right : List V) (a b : V) :=
  ∃ id old dst, a = .pair id old ∧ b = .pair id dst ∧ Moved left right id old dst

theorem place_along {lib s left right xs result}
    (layout : Holds s xs) (same : left.length = right.length)
    (run : eval lib s (playEnv left right) placeZones = .ok (.many .seq entryT result)) :
    Along (ActionMove left right) (xs.map Token.value) result := by
  obtain ⟨ps,pairRun,pairOk⟩ := selected_pairs lib s left right same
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
  exact movement pairOk (.inl rfl) folded

end Rule.Deal.Evidence
