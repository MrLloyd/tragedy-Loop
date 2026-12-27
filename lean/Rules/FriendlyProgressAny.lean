import Rules.FriendlyProgressAnyPhase
import Rules.ProgressTail
namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 7000
set_option maxHeartbeats 750000

theorem phase_bit {lib} {s : Snapshot} {env v} (gate : E) (x : String)
    (known : s.now.lookup "phase" = some v) :
    yes (eval lib s env (both gate ((f "phase").eq (txt x)))) =
      (yes (eval lib s env gate) && (v == .key "文本" x)) := by
  have read : eval lib s env ((f "phase").eq (txt x)) = .ok (.b (v == .key "文本" x)) := by
    rw [E.eq,eval.eq_5,f,eval.eq_3,readAt,known,txt,E.key,eval.eq_1]
    rfl
  rw [both,eval.eq_6]
  cases eval lib s env gate with
  | error _ => rfl
  | ok t =>
    cases t <;> try rfl
    case b b =>
      cases b
      · rw [E.b,eval.eq_1]; rfl
      · change yes (eval lib s env ((f "phase").eq (txt x))) = _
        rw [read]
        cases v == V.key "文本" x <;> rfl

def anyRows := [(five,Flow.jump "五任意"),((f "phase").eq (txt "6"),Flow.jump "六友好"),
    ((f "phase").eq (txt "9"),Flow.jump "九任意")]
def anyNode := stepTail "任意步尾" 48 anyRows

theorem phase_exit {p s n winner demand a b c d}
    (verified : verify p = .ok ()) (full : Complete p.schema (snapshot s)) (mem : n ∈ p.nodes)
    (permit : grant p.schema n.point .now "phase" = some Casting.textT)
    (phase : Phase.Accept s)
    (routes : n.effect.exits =
      [(no (empty winner),.endGame winner),(both (empty winner) demand,.push a),
       (both (both (empty winner) (no demand)) ((f "phase").eq (txt "5")),.push b),
       (both (both (empty winner) (no demand)) ((f "phase").eq (txt "6")),.push c),
       (both (both (empty winner) (no demand)) ((f "phase").eq (txt "9")),.push d)]) :
    Connections p s n := by
  obtain ⟨_,checked⟩ := verify_checked verified mem
  apply connect checked full
  intro env fit
  obtain ⟨x,options,raw⟩ := phase
  have seen : (restrict p.schema n.point (snapshot s)).now.lookup "phase" = some (.key "文本" x) :=
    (visible_lookup permit s.now).trans raw
  have tested := Rule.Event.Evidence.decided_three (x := no (empty winner)) (nx := empty winner)
    (y := demand) (ny := no demand) (.inl rfl) (.inr rfl)
    (Progress.exit_evaluation checked full fit (out := .endGame winner) (by rw [routes]; simp))
    (Progress.exit_evaluation checked full fit (out := .push a) (by rw [routes]; simp))
  unfold ExitReady exits
  rw [routes]
  simp only [List.filter_cons,List.filter_nil,phase_bit _ _ seen]
  rcases tested with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩ <;>
    simp only [u,v,w,Bool.false_eq_true,if_false,if_true,Bool.false_and,Bool.true_and]
  · refine ⟨_,_,rfl,?_⟩
    intro e
    simp [no,empty,E.size,E.eq,E.n,eval.eq_1,eval.eq_4,eval.eq_5,e,yes,Unary.apply,Binary.apply,
      Bind.bind,Except.bind,Pure.pure,Except.pure] at u
  · exact ⟨_,_,rfl,trivial⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at options
    rcases options with rfl|rfl|rfl <;>
      simp only [beq_iff_eq,V.key.injEq,true_and,and_self,String.reduceEq,if_true,if_false] <;>
      exact ⟨_,_,rfl,trivial⟩

theorem any_progress {c first s} (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s) (pc : s.pc = pcAt "任意步尾") :
    Progress program s := by
  have full := (Invariant.reachable_layout init reachable).1
  apply pick_one (n := anyNode) verified full pc rfl rfl
  · exact fun _ => usable_auto rfl
  · exact fun a => phase_exit (winner := Phase.win) (demand := Stock.anyDemand)
      (a := .unit ⟨"轮末",[]⟩) (b := .unit ⟨"五任意",[]⟩)
      (c := .unit ⟨"六友好",[]⟩) (d := .unit ⟨"九任意",[]⟩)
      verified full a.1 (by decide +kernel) (Phase.allowed init reachable pc) rfl

end Rule.Friendly.Evidence
