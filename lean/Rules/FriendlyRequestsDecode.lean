import Rules.FriendlyRequestsList

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


def word (name : String) := V.key "文本" name

theorem converts {lib s env k sort name found src defaultTerm t xs init}
    (distinct : ("解." ++ name == name) = false)
    (free : SameBatch.avoids name k && SameBatch.avoids ("解." ++ name) k)
    (needle : eval lib s env k = .ok (word found))
    (input : eval lib s env src = .ok (.many .seq t xs))
    (start : eval lib s env defaultTerm = .ok init)
    (typed : ∀ a ∈ xs, ∃ z, a = V.key sort z)
    (mem : V.key sort found ∈ xs) :
    eval lib s env (Friendly.typed src k defaultTerm name) = .ok (.key sort found) := by
  rw [Friendly.typed,Death.eval_at_fold input start]
  have held : ∀ x y, eval lib s ((name,x)::("解." ++ name,y)::env) k = .ok (word found) := by
    intro x y
    obtain ⟨fst,snd⟩ := Bool.and_eq_true_iff.mp free
    exact (SameBatch.omission lib s _ x _ k fst []).trans
      ((SameBatch.omission lib s _ y _ k snd []).trans needle)
  clear input start
  suffices all : V.key sort found ∈ xs ∨ init = V.key sort found →
      xs.foldlM (fun y x => eval lib s ((name,x)::("解." ++ name,y)::env)
        (.cond ((text (v name)).eq k) (v name) (v ("解." ++ name)))) init = .ok (.key sort found) from
    all (.inl mem)
  clear mem
  induction xs generalizing init with
  | nil =>
    rintro (h|rfl)
    · contradiction
    · rfl
  | cons x xs ih =>
    obtain ⟨z,rfl⟩ := typed x (List.mem_cons_self ..)
    have test : eval lib s ((name,.key sort z)::("解." ++ name,init)::env)
        ((text (v name)).eq k) = .ok (.b (z == found)) := by
      rw [E.eq,eval.eq_5,held]
      simp [word,text,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,Unary.apply,Binary.apply,
        Bind.bind,Except.bind]
      exact Bool.eq_iff_iff.mpr (by simp)
    intro remains
    have tail := fun a => ih (init := a) (typed := fun y q => typed y (List.mem_cons_of_mem _ q))
    rw [List.foldlM_cons,Death.eval_cond test]
    by_cases equal : z = found
    · subst z
      rw [if_pos (by simp),v,eval.eq_2,List.lookup_cons,beq_self_eq_true]
      exact tail (.key sort found) (.inr rfl)
    · rw [if_neg (by simp [equal]),v,eval.eq_2,List.lookup_cons,distinct,
          List.lookup_cons,beq_self_eq_true]
      exact tail init (remains.imp_left (fun q =>
        (List.mem_cons.mp q).resolve_left (fun e => equal (V.key.inj e).2.symm)))

theorem decode_card {lib s env e name} (link : ListLink lib) (roster : Roster s)
    (scope : Scope s.now) (fresh : SameBatch.avoids "卡名" e && SameBatch.avoids "解.卡名" e)
    (nameOf : eval lib s env e = .ok (word name)) (mem : V.key "卡" name ∈ Invariant.entities s.now) :
    eval lib s env (asCard e) = .ok (.key "卡" name) := by
  unfold asCard
  refine converts (by decide) fresh nameOf (at_entities roster link env)
    (show eval lib s env (card "") = .ok (.key "卡" "") by rw [card,E.key,eval.eq_1];rfl) ?_ mem
  intro a h
  obtain ⟨c,_,eq⟩ := scope.crew.listed _ h
  exact ⟨c,eq⟩

theorem decode_token {lib s env e name}
    (fresh : SameBatch.avoids "名种" e && SameBatch.avoids "解.名种" e)
    (nameOf : eval lib s env e = .ok (word name)) (mem : name ∈ kinds) :
    eval lib s env (asToken e) = .ok (.key "种类" name) := by
  unfold asToken
  have src : eval lib s env tokenNames = .ok (.many .seq tokenT (kinds.map (V.key "种类"))) := by
    rw [tokenNames,klist,eval.eq_1];rfl
  refine converts (by decide) fresh nameOf src
    (show eval lib s env (token "") = .ok (.key "种类" "") by rw [token,E.key,eval.eq_1];rfl)
    ?_ (List.mem_map_of_mem mem)
  intro a h
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
  exact ⟨c,rfl⟩

theorem decoded_place {lib s env e name} (link : ListLink lib) (roster : Roster s)
    (scope : Scope s.now) (fresh : SameBatch.avoids "卡名" e && SameBatch.avoids "解.卡名" e)
    (fixed : independent "卡注入" (asCard e))
    (nameOf : eval lib s env e = .ok (word name)) (mem : V.key "卡" name ∈ Invariant.entities s.now) :
    eval lib s env (fromCard (asCard e)) = .ok (.key "位置" name) := by
  obtain ⟨c,listed,eq⟩ := scope.crew.listed _ mem
  cases eq
  exact card_value fixed (decode_card link roster scope fresh nameOf mem) listed

end Rule.Ledger.Friend
