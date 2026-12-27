import Rules.ProgressPack
import Rules.ProgressSolo
import Rules.AnswerRank
import Rules.FriendlyReviewTotal

namespace Rule.Progress
open Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

theorem reachable_progress {c first s}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (live : outcome s = none) :
    Safety.Progress Round.program s := by
  obtain ⟨k,pc,ok|last⟩ := cases_of_nonterminal init reachable live
  · exact reachable_proven verified init reachable pc ok
  simp only [pending,List.mem_cons,List.not_mem_nil,or_false] at last
  rcases last with rfl|rfl|rfl
  · exact dispatch_progress verified init reachable pc
  · exact reasoning_progress verified init reachable pc
  · exact Finale.answer_progress verified init reachable pc (eligible_reach init reachable pc (by decide))

theorem all_modes {c first s}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (live : outcome s = none) :
    Safety.Progress Round.program s ∧ Ready Round.program s ∧ Friendly.Evidence.ReviewedProgress s := by
  have progress := reachable_progress verified init reachable live
  exact ⟨progress,(reachable_iff verified (Invariant.initial_full init) reachable).mp progress,
    Friendly.Evidence.reachable_review verified init reachable progress⟩

theorem tail_H {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) : Invariant.Tail s := by
  refine ⟨?_,?_,?_⟩
  · intro pc
    obtain ⟨_,_,look,_,_,xs,rfl,m⟩ := (locked_reach init reachable _ pc (by decide)).1
    simp only [Invariant.items,look]
    exact List.ne_nil_of_mem m
  · intro pc
    obtain ⟨_,_,_,_,_,_,a⟩ := Finale.Answers.answered_at init reachable pc
    exact ⟨_,a⟩
  · intro pc
    obtain ⟨xs,_,_,_,letters,_,label,_⟩ := (locked_reach init reachable _ pc (by decide)).2 rfl
    rcases letters_H init reachable with empty|⟨_,perm⟩
    · simp only [Invariant.items,letters,Texts,List.map_eq_nil_iff] at empty
      subst xs
      simp at label
    · exact perm.length_eq

end Rule.Progress
