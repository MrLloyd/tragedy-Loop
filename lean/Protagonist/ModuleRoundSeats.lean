import Protagonist.ModuleRoundPhase

/-! 利用真实出口守卫区分六友好转出、七事件被调和尾部的立即结束。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Friendly.Evidence Rule.Event.Evidence
set_option maxRecDepth 26000
set_option maxHeartbeats 2300000

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}

theorem sixth_out (e : Transit s t l n env g out)
    (write : singleWrite n.node "phase" Friendly.sixPhase)
    {b : Bool} (gate : sameE g (gate6 b)) :
    t.now.lookup "phase" = some (.key "文本" (if b then "轮末" else "7")) := by
  have h := e.guard
  rw [sameE_eq gate,gate6] at h
  obtain ⟨a,d⟩ := checked_both h
  have old : eval program.library (view n.node.point s) (env ++ n.env)
      (f "eventEnd") = .ok (.b b) := by
    cases b
    · exact unnot (g := f "eventEnd") (b := true) d
    · exact d
  obtain ⟨v,used,actual⟩ := e.write write
  rw [Friendly.sixPhase,Death.eval_cond a,if_pos rfl,Death.eval_cond old] at used
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,txt,E.key,eval.eq_1] at used <;>
    cases used <;> exact actual

theorem beyond (e : Transit s t l n env g out)
    (write : singleWrite n.node "phase" phaseAfter)
    {name : String} (later : t.now.lookup "phase" = some (.key "文本" name)) :
    name ∈ ["终局","商议","C推理","决战准备"] := by
  obtain ⟨v,used,actual⟩ := e.write write
  have h := Option.some.inj (actual.symm.trans later)
  subst v
  rw [phaseAfter] at used
  rcases or_cond used with ⟨_,d⟩|⟨_,next⟩
  · rw [txt,E.key,eval.eq_1] at d;cases d;decide
  rcases or_cond next with ⟨_,d⟩|⟨_,next⟩
  · rw [txt,E.key,eval.eq_1] at d;cases d;decide
  rcases or_cond next with ⟨_,d⟩|⟨_,d⟩ <;> rw [txt,E.key,eval.eq_1] at d <;> cases d <;> decide

theorem phase_range {j first k name allowed b}
    (init : Flow.beginGame program extra j = .ok first) (reach : Reach program first s)
    (phase : s.now.lookup "phase" = some (.key "文本" name)) (pc : s.pc = pcAt k)
    (cert : outsideTest b name allowed = true)
    (ne : name ∉ ["开局","轮初","5","6","8","9","终局","商议","C推理","决战准备"])
    (other : (if b then "轮末" else "7") ≠ name) : k ∈ allowed := by
  induction reach generalizing k with
  | initial =>
    have eq := (V.key.inj (Option.some.inj ((initial_time init).2.2.symm.trans phase))).2
    subst name
    exact False.elim (ne (by decide))
  | @extend s t l prev edge ih =>
    obtain ⟨n,env,g,out,e⟩ := transit Invariant.installed_verify init prev edge
    have check := List.all_eq_true.mp (List.all_eq_true.mp cert _ e.mem) (g,out) e.entry
    rw [e.jump pc] at check
    simp only [outsideArc,Bool.or_eq_true,Bool.and_eq_true] at check
    have full := (Invariant.reachable_layout init prev).1
    rcases check with ((((((allow|inside)|early)|eight)|finish)|⟨write,gate⟩)|⟨⟨⟨hb,ready⟩,w⟩,gate⟩)|⟨absent,h⟩
    · exact List.contains_iff_mem.mp allow
    · have known := Phase.holds init (.extend prev edge) _ pc
      cases p : Phase.zone k <;> rw [p] at known inside <;> try contradiction
      obtain ⟨x,m,r⟩ := known
      have eq := (V.key.inj (Option.some.inj (r.symm.trans phase))).2
      subst name
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> exact False.elim (ne (by decide))
    · have eq := (V.key.inj (Option.some.inj ((cleared e.run early).symm.trans phase))).2
      subst name
      exact False.elim (ne (by decide))
    · obtain ⟨_,_,_,_,read,look⟩ := Rule.Source.committed full e.mem e.run e.bound eight
      rw [txt,E.key,eval.eq_1] at read
      cases read
      have eq := (V.key.inj (Option.some.inj (look.symm.trans phase))).2
      subst name
      exact False.elim (ne (by decide))
    · have h := beyond e finish phase
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> exact False.elim (ne (by decide))
    · exact False.elim (other (V.key.inj (Option.some.inj ((sixth_out e write gate).symm.trans phase))).2)
    · subst b
      have taken := e.guard
      rw [sameE_eq gate] at taken
      obtain ⟨emptyWin,demand⟩ := checked_both taken
      have eq := (tail_fields e ready w emptyWin demand).symm.trans phase
      exact False.elim (other (V.key.inj (Option.some.inj eq)).2)
    · have old : s.now.lookup "phase" = some (.key "文本" name) := by
        rcases h with before|⟨⟨ready,w⟩,stay⟩
        · exact phase_previous e full phase before
        obtain ⟨emptyWin,noDemand⟩ := checked_both (a := empty Phase.win) (b := no Stock.anyDemand)
          (Phase.starts_yes stay e.guard)
        exact (tail_fields e ready w emptyWin (unnot noDemand)).symm.trans phase
      have present := List.contains_iff_mem.mpr (ih old e.pc)
      rw [present] at absent; contradiction

theorem phase_seven {j first k} (init : Flow.beginGame program extra j = .ok first)
    (reach : Reach program first s) (phase : s.now.lookup "phase" = some (.key "文本" "7"))
    (pc : s.pc = pcAt k) : k ∈ seventh :=
  phase_range init reach phase pc atSeven (by decide) (by decide)

theorem phase_end {j first k} (init : Flow.beginGame program extra j = .ok first)
    (reach : Reach program first s) (phase : s.now.lookup "phase" = some (.key "文本" "轮末"))
    (pc : s.pc = pcAt k) : k ∈ endingKeys :=
  phase_range init reach phase pc atLast (by decide) (by decide)

end Joint.ModuleSupport.Delta
