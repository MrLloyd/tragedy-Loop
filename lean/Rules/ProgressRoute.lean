import Rules.ProgressSplit

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def dispatchExits : List (E × Machine.Exit) :=
  [(no (empty Round.winNow),.endGame Round.winNow),
   (every [empty Round.winNow,Round.isNext,Flow.hand],Flow.jump "手下初区"),
   (every [empty Round.winNow,Round.isNext,no Flow.hand],Flow.jump "商议"),
   (both (empty Round.winNow) Round.cReasoning,Flow.jump "整组推理"),
   (every [empty Round.winNow,Round.isDuel,no Round.cReasoning],Flow.jump "决战准备")]

theorem split_targets {s env}
    (eligible : Qualifies s)
    (guard : eval Round.program.library s env (empty Round.winNow) = .ok (.b true)) :
    ∃ b, eval Round.program.library s env Round.isNext = .ok (.b b) ∧
      eval Round.program.library s env Round.isDuel = .ok (.b (!b)) := by
  rcases winner_case eligible guard with h|h
  · refine ⟨true,?_,?_⟩ <;> simp only [Round.isNext,Round.isDuel,E.eq,txt,E.key,
      eval.eq_5,eval.eq_1,h,Bind.bind,Except.bind,Binary.apply,Pure.pure,Except.pure] <;> simp <;> decide
  · refine ⟨false,?_,?_⟩ <;> simp only [Round.isNext,Round.isDuel,E.eq,txt,E.key,
      eval.eq_5,eval.eq_1,h,Bind.bind,Except.bind,Binary.apply,Pure.pure,Except.pure] <;> simp <;> decide

theorem dispatch_connections {s n}
    (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s))
    (eligible : Qualifies (view n.point s))
    (mem : n ∈ Round.program.nodes) (routes : n.effect.exits = dispatchExits) :
    Connections Round.program s n := by
  obtain ⟨_,checked⟩ := verify_checked verified mem
  apply connect checked full
  intro env fit
  obtain ⟨flag,win⟩ := guard_value checked full fit (g := no (empty Round.winNow))
    (out := .endGame Round.winNow) (by rw [routes]; exact List.mem_iff_getElem?.mpr ⟨0,rfl⟩)
  obtain ⟨_,h1⟩ := guard_value checked full fit
    (g := every [empty Round.winNow,Round.isNext,Flow.hand])
    (out := Flow.jump "手下初区") (by rw [routes]; exact List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
  obtain ⟨b,h2⟩ := guard_value checked full fit
    (g := both (empty Round.winNow) Round.cReasoning)
    (out := Flow.jump "整组推理") (by rw [routes]; exact List.mem_iff_getElem?.mpr ⟨3,rfl⟩)
  have emptyTest := Event.Evidence.flip_exact (b := empty Round.winNow) (.inl rfl) win
  unfold ExitReady exits
  rw [routes,dispatchExits]
  simp only [List.filter_cons,List.filter_nil,win,yes,every,List.foldr_cons,List.foldr_nil,both,
    Death.eval_cond emptyTest] at h1 h2 ⊢
  cases flag
  · simp only [Bool.not_false,if_true, Bool.false_eq_true,if_false] at h1 h2 ⊢
    obtain ⟨nxt,test,duel⟩ := split_targets eligible emptyTest
    simp only [view] at test duel
    simp only [Death.eval_cond test,Death.eval_cond duel,h2] at h1 ⊢
    cases nxt
    · have paired := Event.Evidence.flip_exact (b := no Round.cReasoning) (.inr rfl) h2
      simp only [Death.eval_cond paired]
      cases b <;> simp [Bool.not_true,Bool.not_false,E.b,eval.eq_1,Pure.pure,Except.pure] <;>
        exact ⟨_,_,⟨rfl,rfl⟩,trivial⟩
    · simp only [if_true] at h1
      obtain ⟨q,hq⟩ := cond_bit h1
      have opposite := Event.Evidence.flip_exact (b := no Flow.hand) (.inr rfl) hq
      have noC : b = false := by
        unfold Round.cReasoning both at h2
        rw [Death.eval_cond duel] at h2
        simp [E.b,eval.eq_1,Pure.pure,Except.pure] at h2
        exact h2
      rw [noC]
      cases q <;> simp [Death.eval_cond hq,Death.eval_cond opposite,E.b,eval.eq_1,Pure.pure,Except.pure] <;>
        exact ⟨_,_,⟨rfl,rfl⟩,trivial⟩
  · simp only [Bool.not_true,Bool.false_eq_true,if_false,if_true,E.b,eval.eq_1,
      Pure.pure,Except.pure]
    refine ⟨_,_,rfl,?_⟩
    intro none
    simp [empty,E.eq,E.size,E.n,eval.eq_1,eval.eq_4,eval.eq_5,none,Bind.bind,Except.bind,
      Unary.apply,Binary.apply,Pure.pure,Except.pure] at emptyTest

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem dispatch_progress {c first s}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pc : s.pc = pcAt "分流") :
    Safety.Progress Round.program s := by
  have full := (Invariant.reachable_layout init reachable).1
  apply simple (n := row "分流" 0) verified full pc rfl rfl rfl
  intro mem
  exact dispatch_connections verified full (reaches_qualified init reachable) mem rfl

end Rule.Progress
