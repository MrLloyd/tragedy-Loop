import Rules.ProgressView
import Rules.AnswerGuard

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

theorem or_cond {lib s env x a b u}
    (run : eval lib s env (.cond x a b) = .ok u) :
    (eval lib s env x = .ok (.b true) ∧ eval lib s env a = .ok u) ∨
    (eval lib s env x = .ok (.b false) ∧ eval lib s env b = .ok u) := by
  obtain ⟨flag,e⟩ := cond_bit run
  rw [Death.eval_cond e] at run
  cases flag
  · exact .inr ⟨e,run⟩
  · exact .inl ⟨e,run⟩

def branchLib := after Round.program.library "G11.轮末分流"
def branchArg := Stock.failed.pair ((moduleIs "WM").pair
  (Stock.meter.pair ((sub (f "loops") (f "loop")).pair
    (either (moduleIs "LL") ((f "d").eq (.un .just (.n 1)))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem split_links :
    Linked Round.program.library "G11.轮末分流" "_单位" (.call "G11.余轮" branchArg) ∧
    Linked branchLib "G11.余轮" "终轮" Dusk.route.body :=
  ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩

theorem split_body {s env result}
    (run : eval Round.program.library s env Round.route = .ok result) :
    ∃ x rest, eval branchLib s [("_单位",.b true)] branchArg = .ok x ∧
      eval rest s [("终轮",x)] Dusk.route.body = .ok result := by
  rw [Round.route,unit_call split_links.1] at run
  change eval branchLib s _ _ = _ at run
  rw [eval.eq_9] at run
  obtain ⟨arg,q,h⟩ := ok_bind run
  obtain ⟨d,tail,site,name,body⟩ := split_links.2
  rw [site] at h
  exact ⟨arg,tail,q,by rw [← name,← body]; exact h⟩

theorem split_result {s env result}
    (run : eval Round.program.library s env Round.route = .ok result) :
    result = .key "文本" "胜利" ∨ result = .key "文本" "J胜" ∨
    result = .key "文本" "下一轮" ∨ result = .key "文本" "决战准备" := by
  obtain ⟨x,tail,_,h⟩ := split_body run
  rcases or_cond h with ⟨_,a⟩|⟨_,a⟩
  · rcases or_cond a with ⟨_,b⟩|⟨_,b⟩
    · rw [txt,E.key,eval.eq_1] at b; cases b; exact .inr (.inr (.inl rfl))
    · rcases or_cond b with ⟨_,c⟩|⟨_,c⟩ <;> rw [txt,E.key,eval.eq_1] at c <;> cases c
      · exact .inr (.inr (.inr rfl))
      · exact .inr (.inl rfl)
  · rw [txt,E.key,eval.eq_1] at a; cases a; exact .inl rfl

theorem equality_arg {lib s env x a b}
    (test : eval lib s env (x.eq (txt a)) = .ok (.b b)) :
    ∃ val, eval lib s env x = .ok val ∧ (val = V.key "文本" a ↔ b = true) := by
  rw [E.eq,eval.eq_5,txt,E.key,eval.eq_1] at test
  obtain ⟨val,hit,h⟩ := ok_bind test
  obtain ⟨_,e,ok⟩ := ok_bind h
  cases e
  cases ok
  exact ⟨_,hit,beq_iff_eq.symm⟩

theorem winner_case {s env}
    (eligible : Qualifies s)
    (guard : eval Round.program.library s env (empty Round.winNow) = .ok (.b true)) :
    eval Round.program.library s env Round.route = .ok (.key "文本" "下一轮") ∨
    eval Round.program.library s env Round.route = .ok (.key "文本" "决战准备") := by
  obtain ⟨k,t,run⟩ := Finale.Answers.empty_run guard
  rcases or_cond run with ⟨_,rest⟩|⟨e,out⟩
  · rcases or_cond rest with ⟨_,accepted⟩|⟨won,other⟩
    · obtain ⟨_,_,_,_,eq,m⟩ := eligible accepted
      cases eq
      contradiction
    rcases or_cond other with ⟨_,author⟩|⟨jw,_⟩
    · rw [History.author,klist,eval.eq_1] at author; cases author
    obtain ⟨v,value,noWin⟩ := equality_arg won
    obtain ⟨u,otherValue,noAuthor⟩ := equality_arg jw
    rw [value] at otherValue
    cases otherValue
    rcases split_result value with win|auth|next|prepare
    · cases noWin.mp win
    · cases noAuthor.mp auth
    · exact .inl (next ▸ value)
    · exact .inr (prepare ▸ value)
  · simp [empty,E.eq,E.size,E.n,eval.eq_1,eval.eq_4,eval.eq_5,out,Bind.bind,Except.bind,
      Unary.apply,Binary.apply,Pure.pure,Except.pure] at e

end Rule.Progress
