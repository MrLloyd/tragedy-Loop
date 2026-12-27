import Rules.AnswerSelected
namespace Rule.Finale.Answers
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting Round Rule.Progress

theorem answered_at {c first s} (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) (pc : s.pc = pcAt "判定") : Current s := by
  cases reach with
  | initial =>
    rw [(initial_control init).2] at pc
    exact False.elim ((by decide : "首队长" ≠ "判定")
      (congrArg Control.Frame.address (Control.Work.run.inj (Control.Cursor.live.inj pc).1)))
  | extend prev edge => exact (selected (Invariant.reachable_layout init prev).1 edge pc).1

theorem fewer {key : V} {xs : List V} (h : key ∈ xs) :
    (xs.filter fun y => !(y == key)).length < xs.length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x = key
    · subst x
      simp only [List.filter_cons,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,if_false,List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le ..)
    · have lt := ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq))
      simpa [List.filter_cons,eq] using lt

theorem decline {c first s t l} (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) (here : s.pc = pcAt "判定")
    (edge : step program s l = .ok t) (pc : t.pc = pcAt "答题") (seats : Eligible t) :
    countLeft t < countLeft s := by
  obtain ⟨_,_,k,r,old,mem,a⟩ := answered_at init reach here
  obtain ⟨_,_,_,_,env,keys,stable,ans,push⟩ :=
    (previous (Invariant.reachable_layout init reach).1 edge pc seats).2 here
  rw [old] at keys
  cases keys
  have granted : grant program.schema 92 .now "answer" = some (.opt answerT) := by decide +kernel
  have h : (scene s 92).now.lookup "answer" = some (.just (.pair k r)) := by
    simp only [scene,restrict,visible_lookup granted]
    exact a
  have result : eval program.library (scene s 92) env Flow.answer = .ok (.pair k r) := by
    rw [Flow.answer,Casting.get,eval.eq_5,field_now h]
    simp only [E.pair,card,txt,role,E.key,eval.eq_1,eval.eq_5]
    rfl
  rw [result] at ans
  cases ans
  simp only [countLeft,stable,old,push,remove_key]
  exact fewer mem

end Rule.Finale.Answers
