import Rules.ProgressNewAct
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine
open Friendly.Evidence.Phase (win stay starts starts_yes)

theorem empty_from {lib s env x kind ty}
    (emptyValue : eval lib s env x = .ok (.many kind ty [])) :
    eval lib s env (empty x) = .ok (.b true) := by
  simp [empty,E.eq,E.size,E.n,eval.eq_1,eval.eq_4,eval.eq_5,emptyValue,Bind.bind,Except.bind,
    Binary.apply,Unary.apply,Pure.pure,Except.pure]

theorem winning_empty {lib s env tag number field kind ty}
    (noWin : eval lib s env (Round.winning tag number field) = .ok (.many kind ty [])) :
    eval lib s env (empty (f "winners")) = .ok (.b true) := by
  rcases or_cond noWin with ⟨h,_⟩|⟨_,e⟩
  · exact (checked_both h).1
  · exact empty_from e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem win_link : Linked Round.program.library "LL.验锁" "阶段名" (Round.lockAt (v "阶段名")) :=
  ⟨_,_,rfl,rfl,rfl⟩

theorem clear_winners {s env}
    (noWin : eval Round.program.library s env (empty win) = .ok (.b true)) :
    eval Round.program.library s env (empty (f "winners")) = .ok (.b true) := by
  obtain ⟨_,_,run⟩ := Finale.Answers.empty_run noWin
  obtain ⟨d,rest,hit,name,body⟩ := win_link
  rw [win,eval.eq_9,hit] at run
  obtain ⟨arg,_,h⟩ := ok_bind run
  change eval rest s [(d.arg,arg)] d.body = _ at h
  rw [body] at h
  have ok : eval rest s [(d.arg,arg)] (empty (f "winners")) = .ok (.b true) := by
    rcases or_cond h with ⟨_,x⟩|⟨_,y⟩
    · exact winning_empty x
    rcases or_cond y with ⟨_,u⟩|⟨_,z⟩
    · exact winning_empty u
    · exact empty_from z
  simpa only [empty,E.eq,E.size,E.n,f,eval.eq_5,eval.eq_4,eval.eq_3,eval.eq_1] using ok

def cut := either Stock.anyDemand (no (empty (f "winners")))

theorem exclusion {s t : Snapshot} {a b}
    (demand : s.now.lookup "demands" = t.now.lookup "demands")
    (wins : s.now.lookup "winners" = t.now.lookup "winners")
    (halt : eval Round.program.library s a cut = .ok (.b true))
    (move : eval Round.program.library t b stay = .ok (.b true)) : False := by
  obtain ⟨e,noDemand⟩ := checked_both move
  have old : eval Round.program.library s a Stock.anyDemand = .ok (.b false) := by
    have base := Event.Evidence.flip_exact (b := Stock.anyDemand) (.inl rfl) noDemand
    simpa only [Stock.anyDemand,no,empty,E.eq,E.size,E.n,f,eval.eq_5,eval.eq_4,eval.eq_3,
      eval.eq_1,readAt,demand,Bool.not_true] using base
  have ready : eval Round.program.library s a (empty (f "winners")) = .ok (.b true) := by
    simpa only [empty,E.eq,E.size,E.n,f,eval.eq_5,eval.eq_4,eval.eq_3,eval.eq_1,readAt,wins]
      using clear_winners e
  rw [cut,either,Death.eval_cond old,if_neg (by decide),no,eval.eq_4,ready] at halt
  cases halt

def haltShape (n : Node) (g : E) : Target → Bool
  | .jump k => n.key != "任意步尾" || k == "轮末" || starts stay g
  | _ => true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1700000 in
theorem halt_graph : Round.program.nodes.all (fun n =>
    n.effect.exits.all fun e => haltShape n e.1 (target e.2)) = true := by decide +kernel

theorem stop_reentry {c first s t u n env g out l k}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (e : Transit s t l n env g out)
    (pc : t.pc = pcAt "任意步尾") (path : Leg t u) (dest : u.pc = pcAt k)
    (key : k ∈ ["五任意","九任意"])
    (guard : sameE g cut = true)
    (p : stableField n.node "demands" = true) (q : stableField n.node "winners" = true) : False := by
  cases path with
  | halt =>
    have bad := same_pc (dest.symm.trans pc)
    subst k
    exact (by decide : "任意步尾" ∉ ["五任意","九任意"]) key
  | step _ edge next =>
    have raw := (reviewStep_iff.mp edge).1
    have later := Reach.extend reach e.raw
    obtain ⟨_,_,_,_,h⟩ := transit verified init later raw
    obtain ⟨j,atJ⟩ := next.live init (.extend later raw) dest
    have shape := List.all_eq_true.mp (List.all_eq_true.mp halt_graph _ h.mem) (_,_) h.entry
    simp only [h.jump atJ,haltShape,same_pc (h.pc.symm.trans pc),bne_self_eq_false,
      Bool.false_or,Bool.or_eq_true,beq_iff_eq] at shape
    rcases shape with rfl|beginning
    · have family : ["五任意","九任意"] ⊆ stops := by decide
      have possible := path_front verified init (.extend later raw) next atJ dest (family key)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl <;> exact (by decide : _ ∉ fronts "轮末") possible
    have halt := e.guard
    rw [sameE_eq guard,any_view e.mem] at halt
    have go := starts_yes beginning h.guard
    rw [any_view h.mem] at go
    exact exclusion (Friendly.Evidence.Phase.lifted (e.unchanged p).symm)
      (Friendly.Evidence.Phase.lifted (e.unchanged q).symm) halt go

end Rule.Progress
