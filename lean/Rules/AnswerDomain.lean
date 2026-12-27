import Rules.AnswerTable
namespace Rule.Finale.Answers
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting Round Rule.Progress

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def answerLib := after program.library "G9.答题域"
def withoutLib := after program.library "G9.无题胜者"
def winnersLib := after program.library "G9.胜者"
def markLib := after program.library "G9.已答"
def unitEnv : Row := [("_单位",.b true)]
def menu := expr "G9.答题域"
def todo := expr "G9.余题"
def noQs := E.cond (empty todo) locked (.empty .seq Deal.seatT)

theorem entry (s env) : eval program.library s env menu = eval answerLib s unitEnv domain :=
  unit_call (by exact ⟨_,_,rfl,rfl,rfl⟩) _ _
theorem outstanding (s env) : eval answerLib s env todo = eval qLib s unitEnv openQuestions := by
  have link : Linked answerLib "G9.余题" "_单位" openQuestions := ⟨_,_,rfl,rfl,rfl⟩
  exact unit_call link _ _
theorem skip_call (s env) : eval program.library s env Flow.skip = eval withoutLib s unitEnv noQs :=
  unit_call (by exact ⟨_,_,rfl,rfl,rfl⟩) _ _
theorem initial_todo (s env) : eval withoutLib s env todo = eval qLib s unitEnv openQuestions := by
  have link : Linked withoutLib "G9.余题" "_单位" openQuestions := ⟨_,_,rfl,rfl,rfl⟩
  exact unit_call link _ _
theorem winner_todo (s env) : eval winnersLib s env todo = eval qLib s unitEnv openQuestions := by
  have link : Linked winnersLib "G9.余题" "_单位" openQuestions := ⟨_,_,rfl,rfl,rfl⟩
  exact unit_call link _ _

private theorem no_nil {a t u x} :
    Binary.apply .append a (.many .seq u [x]) ≠ .ok (.many .seq t []) := by
  intro h
  cases a <;> try contradiction
  case many k v xs =>
    cases k with
    | seq => cases xs <;> cases h
    | set | bag => cases h

theorem ids_positive {lib s env t} :
    eval lib s env ids ≠ .ok (.many .seq t []) := by
  intro run
  rw [ids,eval.eq_8] at run
  obtain ⟨_,_,r⟩ := ok_bind run
  split at r <;> try contradiction
  obtain ⟨_,ini,loop⟩ := ok_bind r
  refine Agree.accumulates (fun u => u ≠ .many .seq t []) ?_ loop ?_ rfl
  · rw [E.one,eval.eq_4] at ini
    obtain ⟨_,_,p⟩ := ok_bind ini
    cases p
    intro h
    cases h
  intro a x b _ ih h eq
  subst b
  rw [eval.eq_6] at h
  obtain ⟨_,_,tail⟩ := ok_bind h
  split at tail <;> try contradiction
  split at tail
  · simp [v,eval.eq_2,List.lookup_cons,need] at tail
    exact ih tail
  · rw [E.cat,eval.eq_5] at tail
    obtain ⟨y,_,tail⟩ := ok_bind tail
    obtain ⟨_,single,p⟩ := ok_bind tail
    rw [E.one,eval.eq_4] at single
    obtain ⟨_,_,made⟩ := ok_bind single
    cases made
    exact no_nil p

theorem menu_positive {s} (full : Complete program.schema (snapshot s)) (q : available s) :
    Positive program.library (scene s 91) menu := by
  intro t run
  rw [entry,domain,eval.eq_7] at run
  obtain ⟨u,values,run⟩ := ok_bind run
  have idLink : Linked answerLib "G9.身份域" "_单位" ids := ⟨_,_,rfl,rfl,rfl⟩
  rw [unit_call idLink] at values
  apply positive_flat run _ _ rfl
  · intro t empty
    change eval answerLib _ _ todo = _ at empty
    obtain ⟨_,_,keys,ok⟩ := q
    rw [outstanding,open_eq keys (held full (by decide : 91 ∈ [90,91,92]))] at empty
    exact ok (V.many.inj (Except.ok.inj empty)).2.2
  · rintro x ⟨_,_,_,h⟩
    refine positive_collection ?_ h
    intro ty hit
    simp [v,eval.eq_2,List.lookup_cons,need] at hit
    subst u
    exact ids_positive values

def Eligible (s : State) := ∀ t, s.now.lookup "eligible" ≠ some (.many .seq t [])

theorem live_menu {s} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) (pc : s.pc = pcAt "答题")
    (eligible : Eligible s) (q : available s) : Safety.Progress program s := by
  let n := Rule.Progress.row "答题" 0
  have only : rows "答题" = [n] := rfl
  apply by_node verified full pc (decided_single only rfl)
  · intro m eq on
    have member := listed eq on
    rw [only,List.mem_singleton] at member
    subst m
    refine usable_select (who := locked) (x := menu) rfl ?_ (menu_positive full q)
    intro t h
    change eval program.library (scene s 91) [] locked = _ at h
    rw [locked,f,eval.eq_3,readAt,look s (by decide : 91 ∈ [90,91,92]) (by simp)] at h
    apply eligible t
    cases e : s.now.lookup "eligible" <;> rw [e] at h <;> cases h
    rfl
  · intro m eq on
    have member := listed eq on
    rw [only,List.mem_singleton] at member
    subst m
    exact connect_next (b := .unit ⟨"判定",[]⟩) rfl

end Rule.Finale.Answers
