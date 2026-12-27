import Rules.AnswerGuard
namespace Rule.Finale.Answers
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting Round Rule.Progress

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

theorem judge_right {s env a}
    (v : eval program.library s env Flow.answer = .ok a) :
    eval program.library s env Flow.judged = eval winnersLib s [("答案",a)] winners := by
  have pos : locate "G9.胜者" program.library =
      some (⟨"G9.胜者","答案",answerT,ownersT,winners⟩,winnersLib) := by rfl
  rw [Flow.judged,eval.eq_9,v,pos]; rfl

theorem record_right {s env a}
    (v : eval program.library s env Flow.answer = .ok a) :
    eval program.library s env (.call "G9.已答" Flow.answer) = eval markLib s [("答案",a)] mark := by
  have pos : locate "G9.已答" program.library =
      some (⟨"G9.已答","答案",answerT,seqT questionT,mark⟩,markLib) := by rfl
  rw [eval.eq_9,v,pos]; rfl

private theorem same_call {l r : Library} (pos : locate "G9.判定" l = locate "G9.判定" r) (s env) :
    eval l s env rightAnswer = eval r s env rightAnswer := by
  rw [rightAnswer,eval.eq_9,eval.eq_9,pos,answer,v,eval.eq_2,eval.eq_2]

theorem same_judgment (s env) :
    eval winnersLib s env rightAnswer = eval markLib s env rightAnswer := by
  have pos : locate "G9.判定" winnersLib = locate "G9.判定" markLib := by rfl
  exact same_call pos s env

theorem continuation {s env a} (full : Complete program.schema (snapshot s)) (eligible : Eligible s)
    (ans : eval program.library (scene s 92) env Flow.answer = .ok a)
    (go : eval program.library (scene s 92) env (empty Flow.judged) = .ok (.b true)) :
    eval markLib (scene s 92) [("答案",a)] rightAnswer = .ok (.b true) ∧
    eval winnersLib (scene s 92) [("答案",a)] (empty restAfter) = .ok (.b false) := by
  obtain ⟨k,t,e⟩ := empty_run go
  rw [judge_right ans,winners,eval.eq_6] at e
  obtain ⟨_,test,h⟩ := ok_bind e
  split at h <;> try contradiction
  split at h
  · rename_i correct
    rw [correct,same_judgment] at test
    rw [eval.eq_6] at h
    obtain ⟨_,cond,tail⟩ := ok_bind h
    split at tail <;> try contradiction
    split at tail
    · exact False.elim (active_seats full eligible (by decide : 92 ∈ [90,91,92]) tail)
    · rename_i ne
      rw [Bool.eq_false_iff.mpr ne] at cond
      exact ⟨test,cond⟩
  · rw [writer,klist,eval.eq_1] at h
    cases h

theorem recorded {s a old out}
    (held : s.now.lookup "answered" = some (.many .seq questionT old))
    (yes : eval markLib s [("答案",a)] rightAnswer = .ok (.b true))
    (run : eval markLib s [("答案",a)] mark = .ok out) :
    ∃ key role, a = V.pair key role ∧ out = .many .seq key.ty (key::old) := by
  rw [mark,eval.eq_6,yes] at run
  simp only [Bind.bind,Except.bind,if_true] at run
  rw [E.cat,eval.eq_5,answered,field_now held] at run
  obtain ⟨_,one,app⟩ := ok_bind run
  rw [E.one,eval.eq_4] at one
  obtain ⟨_,item,made⟩ := ok_bind one
  rw [answerKey,E.first,eval.eq_4,answer,v,eval.eq_2] at item
  obtain ⟨_,e,t⟩ := ok_bind item
  cases e
  cases a <;> try contradiction
  cases t
  cases made
  cases app
  exact ⟨_,_,rfl,rfl⟩

theorem remove_key (q old : List V) (key : V) :
    remaining q (key::old) = (remaining q old).filter (fun x => !(x == key)) := by
  unfold remaining
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases same : key = x
  · subst key; simp
  · simp [same,Ne.symm same,Bool.and_comm]

theorem left_at {s key role old}
    (held : s.now.lookup "answered" = some (.many .seq questionT old))
    (go : eval winnersLib s [("答案",.pair key role)] (empty restAfter) = .ok (.b false)) :
    ∃ t q, keyList s = .ok (.many .seq t q) ∧ remaining q (key::old) ≠ [] := by
  obtain ⟨_,_,_,h,nonempty⟩ := empty_result go
  have trace := h
  unfold restAfter keep at trace
  obtain ⟨_,_,_,src,_⟩ := flat_trace trace
  change eval winnersLib s _ todo = _ at src
  rw [winner_todo] at src
  obtain ⟨_,q,keys,eq⟩ := open_inv held src
  cases eq
  have test : eval winnersLib s [("答案",.pair key role)] restAfter =
      .ok (.many .seq questionT (remaining q (key::old))) := by
    rw [restAfter,remove_key]
    refine keep_eval ((winner_todo s _).trans src) ?_
    intro x prev
    simp [neg,no,v,E.eq,answerKey,answer,E.first,eval.eq_4,eval.eq_5,eval.eq_2,
      List.lookup_cons,need,Unary.apply,Binary.apply,Bind.bind,Except.bind]
  exact ⟨_,q,keys,fun nil => Bool.false_ne_true (nonempty.mp
    ((V.many.inj (Except.ok.inj (h.symm.trans test))).2.2.trans nil))⟩

end Rule.Finale.Answers
