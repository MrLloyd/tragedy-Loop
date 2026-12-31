import Protagonist.ModuleLetterSaved

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a : String}
    {q : Query} {root t : State} {snap : Snapshot} {env : Row} {lib : Library}
    {p : Panel} {w : Row} {r : Read}

open Rule.Friendly.Evidence Rule.Agree
variable {j : Lean.Json} {u : State} {n : Normal} {l : Label} {guard : E}
    {out : Machine.Exit} {k : String} {xs : List String} {wins : V}

variable {stop : Bool} {phase : String}

theorem LetterFields.noHost (b : LetterFields g xs snap)
    (branch : eval Round.program.library snap env Round.route = .ok (.key "文本" "J胜")) : False := by
  obtain ⟨_,_,read,run⟩ := split_body branch
  rcases or_cond run with ⟨_,a⟩|⟨_,a⟩
  · rcases or_cond a with ⟨_,z⟩|⟨_,z⟩
    · rw [txt,E.key,eval.eq_1] at z
      exact (by decide : "下一轮" ≠ "J胜") (V.key.inj (Except.ok.inj z)).2
    rcases or_cond z with ⟨_,c⟩|⟨duel,_⟩
    · rw [txt,E.key,eval.eq_1] at c
      exact (by decide : "决战准备" ≠ "J胜") (V.key.inj (Except.ok.inj c)).2
    obtain ⟨_,_,_,r1,rfl⟩ := Event.Routes.pair_run read
    obtain ⟨_,_,_,r2,rfl⟩ := Event.Routes.pair_run r1
    obtain ⟨_,_,_,r3,rfl⟩ := Event.Routes.pair_run r2
    obtain ⟨_,_,_,r4,rfl⟩ := Event.Routes.pair_run r3
    rw [either,Death.eval_cond (b.active _ _),if_pos rfl,E.b,eval.eq_1] at r4
    cases r4
    simp only [E.second,v,eval.eq_4,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply] at duel
    cases duel
  rw [txt,E.key,eval.eq_1] at a
  exact (by decide : "胜利" ≠ "J胜") (V.key.inj (Except.ok.inj a)).2

theorem LetterFields.winners (b : LetterFields g xs snap)
    (cast : Real.Cast s g d) (saved : Frozen snap stop)
    (blank : snap.now.lookup "winners" = some (seatsOf []))
    (won : eval Round.program.library snap env Round.winNow = .ok wins)
    (some_ : wins ≠ seatsOf []) : wins = seatsOf (qualified g.p.x xs stop) := by
  rcases or_cond won with ⟨_,next⟩|⟨_,keep⟩
  · rcases or_cond next with ⟨_,yes⟩|⟨_,more⟩
    · exact Except.ok.inj (yes.symm.trans (b.allow cast saved _))
    rcases or_cond more with ⟨j,_⟩|⟨_,nil⟩
    · obtain ⟨_,read,eq⟩ := equality_arg j
      rw [eq.mpr rfl] at read
      exact False.elim (b.noHost read)
    rw [History.noSeats,E.empty,eval.eq_1] at nil
    exact False.elim (some_ (Except.ok.inj nil).symm)
  rw [field_now blank] at keep
  exact False.elim (some_ (Except.ok.inj keep).symm)

theorem LetterFields.afterPhase (b : LetterFields g xs snap)
    (cast : Real.Cast s g d) (saved : Frozen snap stop)
    (valid : Qualifies snap)
    (post : eval Round.program.library snap env Round.phaseAfter = .ok (.key "文本" phase))
    (dest : phase = "C推理" ∨ phase = "决战准备") :
    (phase == "C推理") = (ruleOff g.p.x "C" && !stop) := by
  rcases or_cond post with ⟨_,done⟩|⟨no,rest⟩
  · rw [txt,E.key,eval.eq_1] at done;cases done;rcases dest with h|h <;> contradiction
  rcases or_cond rest with ⟨_,done⟩|⟨other,end_⟩
  · rw [txt,E.key,eval.eq_1] at done;cases done;rcases dest with h|h <;> contradiction
  have duel : eval Round.program.library snap env Round.isDuel = .ok (.b true) := by
    rcases winner_case valid (unnot no) with next|last
    · rw [Round.isNext,test_eq next,beq_self_eq_true] at other;cases other
    exact test_eq last
  have read := b.c_read (b.allow cast saved) env
  have c : eval Round.program.library snap env Round.cReasoning =
      .ok (.b (ruleOff g.p.x "C" && !stop)) := by
    rw [Round.cReasoning,both,Death.eval_cond duel,if_pos rfl]
    unfold cTest at read
    rw [read]
    cases stop
    · rw [(agree _ b.order).2.1];simp
    · rw [(agree _ b.order).2.2];simp
  rw [Death.eval_cond c] at end_
  cases e : ruleOff g.p.x "C" && !stop <;> rw [e] at end_
  all_goals simp only [Bool.false_eq_true,if_false,if_true,txt,E.key,eval.eq_1] at end_
  all_goals cases end_;rfl

end Joint.ModuleSupport.Letters
