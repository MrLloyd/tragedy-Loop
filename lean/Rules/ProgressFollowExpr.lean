import Rules.ProgressRows
import Rules.DealSafetyReach
namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost Machine

theorem positive_if_empty {lib s env source body k t} :
    eval lib s env (.cond (empty source) (.one .seq body) source) ≠ .ok (.many k t []) := by
  intro run
  by_cases eq : eval lib s env source = .ok (.many k t [])
  · exact positive_default eq run
  rw [eval.eq_6] at run
  obtain ⟨_,_,h⟩ := ok_bind run
  split at h <;> try contradiction
  split at h
  · rw [E.one,eval.eq_4] at h
    obtain ⟨_,_,h⟩ := ok_bind h
    cases h
  · exact eq h

theorem positive_follow {lib s xs k t}
    (typed : Elements xs locT) (agree : Consistent xs) :
    eval lib s [("直接",.many .seq locT xs)] (follow (v "直接")) ≠ .ok (.many k t []) := by
  intro run
  rw [follow,eval.eq_6,(compatible_iff typed).mpr agree] at run
  simp only [Bind.bind,Except.bind,if_true] at run
  rw [eval.eq_7] at run
  obtain ⟨_,_,rest⟩ := ok_bind run
  rw [eval.eq_7] at rest
  obtain ⟨_,_,last⟩ := ok_bind rest
  exact positive_if_empty last

def Agreed (s : State) :=
  ∀ xs, s.now.lookup "moves" = some (.many .seq locT xs) → Consistent xs

theorem real_follow {s pt} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s))
    (granted : grant Round.program.schema pt .now "moves" = some (.many .seq locT))
    (good : Agreed s) :
    ∀ k t, eval Round.program.library (restrict Round.program.schema pt (snapshot s)) []
      Round.following ≠ .ok (.many k t []) := by
  obtain ⟨d,lookup,type⟩ := permission granted
  obtain ⟨_,found,t⟩ := full.1 _ _ lookup
  change Ty.many .seq locT = d.ty at type
  rw [← type] at t
  obtain ⟨xs,rfl,typed⟩ := typed_many t
  have moves : (restrict Round.program.schema pt (snapshot s)).now.lookup "moves" =
      some (.many .seq locT xs) := by
    simp only [restrict,visible_lookup granted,found]
  have wiring : Linked Round.program.library "G2.跟随" "直接" (follow (v "直接")) := by
    have node := fixture (Round.placeAt "后手放置" "放置0" "3" (seat "J")) (List.mem_cons_self ..)
    refine registered (d := ⟨"G2.跟随","直接",seqT locT,seqT (.opt cardT),follow (v "直接")⟩)
      verified node ?_
    apply List.mem_append_right
    apply List.mem_append_right
    apply List.mem_append_left
    unfold roots
    have row : (⟨"G2.跟随","直接",seqT locT,seqT (.opt cardT),follow (v "直接")⟩ : Formula)
      ∈ moveRoots := List.mem_iff_getElem?.mpr ⟨1,rfl⟩
    repeat' first | exact row | apply List.mem_append_left
  obtain ⟨rest,eq⟩ := applied (env := []) wiring (field_now moves)
  intro k t
  rw [Round.following,eq]
  exact positive_follow typed (good _ found)

theorem measured {lib s x} (ok : Returns (eval lib s [] (x.size.eq (.n 1))) .bit) :
    ∃ k t xs, eval lib s [] x = .ok (.many k t xs) := by
  obtain ⟨_,hit,_⟩ := ok
  rw [E.eq,eval.eq_5] at hit
  obtain ⟨_,size,_⟩ := ok_bind hit
  rw [E.size,eval.eq_4] at size
  obtain ⟨v,eq,test⟩ := ok_bind size
  cases v <;> try contradiction
  exact ⟨_,_,_,eq⟩

end Rule.Deal.Evidence
