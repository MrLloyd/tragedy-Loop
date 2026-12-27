import Rules.DealSafetyRows

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost

def ownEnv (p : String) : Row := [("原主",.key "席" p)]
def used (p : String) (xs : List Token) :=
  if p = "J" then [] else xs.flatMap Token.occupied

theorem used_rows {s xs} (layout : Holds s xs) (lib : Library) (p : String) :
    eval lib s (ownEnv p) (.cond (isJ (v "原主")) (.empty .seq placeT) busy) =
      .ok (.many .seq placeT (used p xs)) := by
  have busyEq := busy_rows layout lib (ownEnv p)
  simp [ownEnv] at busyEq
  simp [ownEnv,v,isJ,seat,E.eq,E.key,E.empty,eval.eq_1,eval.eq_2,eval.eq_5,eval.eq_6,
    List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,used,busyEq]
  split <;> rfl

theorem board_prefix {s lib env rest value}
    (ok : eval lib s env (allBoards.cat rest) = .ok value) :
    ∃ more, value = .many .seq placeT (boardValues ++ more) := by
  rw [E.cat,eval.eq_5,allBoards,klist,eval.eq_1] at ok
  obtain ⟨v,h,ok⟩ := ok_bind ok
  cases h
  obtain ⟨extra,_,ok⟩ := ok_bind ok
  cases extra <;> try contradiction
  cases ok
  exact ⟨_,rfl⟩

def unblocked (busy : List V) (x : V) := if busy.contains x then [] else [x]

theorem clean_targets {s lib source busy rows env}
    (values : eval lib s (("主人公已占",.many .seq placeT busy)::env) source =
      .ok (.many .seq placeT rows)) :
    eval lib s (("主人公已占",.many .seq placeT busy)::env)
      (keep "候选落点" source placeT (no ((v "主人公已占").has (v "候选落点")))) =
      .ok (.many .seq placeT (rows.flatMap (unblocked busy))) := by
  unfold keep
  apply flat_rows (encode := id) (by simpa using values)
  intro x hx zs
  by_cases mem : x ∈ busy
  · refine ⟨placeT,?_⟩
    simp [v,no,E.has,E.one,E.empty,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,
      List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,
      unblocked,mem]
  · refine ⟨x.ty,?_⟩
    simp [v,no,E.has,E.one,E.empty,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,
      List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,
      unblocked,mem]

theorem board_targets {s xs lib p places t} (layout : Holds s xs)
    (result : eval lib s (ownEnv p) (targets (v "原主")) = .ok (.many .seq t places)) :
    boardValues.filter (fun x => !(used p xs).contains x) ⊆ places := by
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
  obtain ⟨mem,free⟩ := List.mem_filter.mp hx
  apply List.mem_flatMap.mpr
  exact ⟨x,List.mem_append_left _ mem,by simp [unblocked] at free ⊢; exact free⟩

theorem width {s lib p n}
    (result : eval lib s (ownEnv p) (sizeFor (v "原主")) = .ok (.n n)) :
    ∃ key : Bool, n = if (p == "J") && !key then 3 else 1 := by
  rw [sizeFor,eval.eq_6] at result
  obtain ⟨v,cond,k⟩ := ok_bind result
  split at k <;> try contradiction
  rename_i yes
  by_cases j : p = "J"
  · cases yes
    · rw [if_neg (by decide),E.n,eval.eq_1] at k
      cases k
      exact ⟨true,by simp⟩
    · rw [if_pos rfl,E.n,eval.eq_1] at k
      cases k
      exact ⟨false,by simp [j]⟩
  · simp [ownEnv,Casting.v,both,isJ,seat,E.eq,E.key,E.b,eval.eq_1,eval.eq_2,eval.eq_5,
      eval.eq_6,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,j]
      at cond
    subst yes
    rw [if_neg (by decide),E.n,eval.eq_1] at k
    cases k
    exact ⟨true,by simp⟩

end Rule.Deal.Evidence
