import Rules.FriendlyRequestsRead

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


def fakeRows : List V :=
  boardNames.flatMap fun z => [1,2,3].map fun n =>
    V.pair (word (z ++ "#" ++ toString n)) (.pair (.key "区域" z) (.n n))

theorem fake_data : ∀ x ∈ fakeRows, ∃ z tail, x = V.pair (word z) tail := by
  intro x h
  obtain ⟨a,_,hit⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  exact ⟨_,_,rfl⟩

theorem fake_entries (lib s env) :
    eval lib s env (fieldsOf "密尸名" virtualCorpses Casting.textT) =
      .ok (.many .seq Casting.textT (fakeRows.map Invariant.key)) := by
  rw [fieldsOf,collect,ids_map]
  apply flat_rows (encode := id) (xs := fakeRows) (a := corpseT)
    (by rw [virtualCorpses,List.map_id,eval.eq_1];rfl)
  intro x hit prev
  obtain ⟨z,tail,rfl⟩ := fake_data _ hit
  refine ⟨Casting.textT,?_⟩
  simp only [id,E.one,E.first,v,eval.eq_4,eval.eq_2];rfl

theorem in_corpse {lib s env z out x}
    (scope : Scope s.now)
    (run : eval lib s env (corpses z) = .ok out) (m : Has x out) :
    ∃ a, x = word a ∧
      (V.key "卡" a ∈ Invariant.entities s.now ∨ x ∈ fakeRows.map Invariant.key) := by
  rw [corpses] at run
  rcases Agree.from_cat run m with ⟨_,real,hit⟩|⟨_,virt,hit⟩
  · rw [Finale.texts,collect] at real
    obtain ⟨q,_,_,_,source,known,item,inside⟩ := unpack real hit
    obtain ⟨_,_,_,old,rfl,sub⟩ := keep_sublist source
    obtain ⟨_,_,_,eq,present⟩ := known
    cases eq
    rw [f,eval.eq_3,readAt] at old
    have entity := scope.dead q (by rw [Invariant.items,need_hit old]; exact sub.subset present)
    obtain ⟨a,_,rfl⟩ := scope.crew.listed _ entity
    have mark := Agree.one_run item inside
    rw [text,eval.eq_4,v,eval.eq_2] at mark
    cases mark
    exact ⟨a,rfl,.inl entity⟩
  · rcases Event.Bound.cond_result virt with yes|no
    · rw [fieldsOf,collect] at yes
      obtain ⟨q,_,_,_,source,known,item,inside⟩ := unpack yes hit
      obtain ⟨_,_,_,old,rfl,sub⟩ := keep_sublist source
      obtain ⟨_,_,_,eq,present⟩ := known
      cases eq
      have same : eval lib s env virtualCorpses = .ok (.many .seq corpseT fakeRows) := by
        rw [virtualCorpses,eval.eq_1];rfl
      rw [same] at old
      cases old
      have here := sub.subset present
      obtain ⟨a,tail,rfl⟩ := fake_data _ here
      have mark := Agree.one_run item inside
      rw [E.first,eval.eq_4,v,eval.eq_2] at mark
      cases mark
      exact ⟨a,rfl,.inr (List.mem_map.mpr ⟨_,here,rfl⟩)⟩
    · rw [args0,E.empty,eval.eq_1] at no
      cases no
      obtain ⟨_,_,_,eq,h⟩ := hit
      cases eq;contradiction

theorem real_name {lib s env term a}
    (choice : eval lib s env term = .ok (word a))
    (whereTo : V.key "卡" a ∈ Invariant.entities s.now ∨ word a ∈ fakeRows.map Invariant.key)
    (notVirtual : eval lib s env (no (isVirtual term)) = .ok (.b true)) :
    V.key "卡" a ∈ Invariant.entities s.now := by
  refine whereTo.resolve_right ?_
  have denied := unnot notVirtual
  rw [isVirtual,E.has,eval.eq_5,fake_entries,choice] at denied
  simpa [Bind.bind,Except.bind,Binary.apply] using denied

theorem same_target {s lib env}
    (hermit : eval lib s env (explicit "仙人") = .ok (.b true))
    (keep : eval lib s env (both (no (empty atEnd)) (no needNew)) = .ok (.b true)) :
    ∃ y rows, eval lib s env atEnd = .ok rows ∧ Has y rows ∧
      eval lib s env returnName = .ok y := by
  obtain ⟨nonempty,old⟩ := and_yes keep
  have notNew := unnot old
  simp only [needNew,every,List.foldr_cons,List.foldr_nil,both,eval.eq_6,hermit,nonempty,
    Bind.bind,Except.bind,Pure.pure,Except.pure,E.b,eval.eq_1] at notNew
  obtain ⟨flag,ev,done⟩ := ok_bind notNew
  cases flag <;> try contradiction
  rename_i flag
  cases flag <;> cases done
  have found := unnot ev
  obtain ⟨_,_,left,right,_⟩ := Event.Bound.bin_result found
  obtain ⟨_,run,member⟩ := Progress.member_trace right found
  exact ⟨_,_,run,member.mpr rfl,by rw [returnName,Death.eval_cond hermit,if_pos rfl];exact right⟩

end Rule.Ledger.Friend
