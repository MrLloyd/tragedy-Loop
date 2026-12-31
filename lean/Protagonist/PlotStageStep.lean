import Protagonist.PlotStage
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power Rule.Round Rule.Event.Evidence
  Rule.Friendly Rule.Friendly.Evidence.Gift
set_option maxRecDepth 26000
set_option maxHeartbeats 2500000

def fifthPhase (s : State) := s.now.lookup "phase" = some (.key "文本" "5")
def FifthStage (s : State) (k : String) :=
  k ∈ inFive ∧ (k ∈ activeRegion → SafeGift s)

theorem existing_prior {lib snap env x} (valid : existing x = true)
    (r : eval lib snap env x = .ok (.key "文本" "5")) :
    snap.now.lookup "phase" = some (.key "文本" "5") := by
  induction x using existing.induct with
  | case1 sort k =>
    rw [eval.eq_1] at r
    cases r
    cases valid
  | case2 k =>
    rw [existing,beq_iff_eq] at valid
    subst k
    rw [eval.eq_3,readAt] at r
    exact need_hit r
  | case3 _ _ _ ia ib =>
    rw [existing,Bool.and_eq_true] at valid
    rcases Event.Bound.cond_result r with a|b
    · exact ia valid.1 a
    · exact ib valid.2 b
  | case4 e _ _ _ => rw [existing] at valid <;> first | contradiction | assumption

theorem bad_gift {lib snap env s expr} (safe : SafeGift s)
    (same : snap.now.lookup "activeUse" = s.now.lookup "activeUse")
    (check : badName expr = true) (taken : eval lib snap env expr = .ok (.b true)) : False := by
  simp only [badName,Bool.or_eq_true] at check
  rcases check with (((a|a)|a)|a)|a <;> rw [sameE_eq a] at taken <;>
    exact not_explicit safe same (by decide) taken

theorem denied_gift {lib snap env s expr} (safe : SafeGift s)
    (same : snap.now.lookup "activeUse" = s.now.lookup "activeUse")
    (check : refuses expr = true) (taken : eval lib snap env expr = .ok (.b true)) : False := by
  induction expr using refuses.induct with
  | case1 a b ih =>
    have pair := checked_both (show eval lib snap env (both a b) = .ok (.b true) from taken)
    rw [refuses,Bool.or_eq_true] at check
    exact check.elim (fun bad => bad_gift safe same bad pair.1) (fun c => ih c pair.2)
  | case2 e _ =>
    rw [refuses] at check <;> try assumption
    exact bad_gift safe same check taken

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}

theorem restored_earlier (e : Transit s t l n env g out) (phase : fifthPhase t)
    (restore : restoreFive n.node = true) : False := by
  simp only [restoreFive,Bool.and_eq_true,Bool.not_eq_true,List.contains_iff_mem] at restore
  obtain ⟨_,_,read,look⟩ := pre_lookup e.run (Agree.containsWrite_mem restore.1) (by simpa using restore.2)
  rw [txt,E.key,eval.eq_1] at read
  cases read
  exact (by decide : "轮初" ≠ "5") (V.key.inj (Option.some.inj (look.symm.trans phase))).2

theorem phase_prior (e : Transit s t l n env g out)
    (full : Complete program.schema (snapshot s)) (phase : fifthPhase t)
    (before : beforeFive n.node = true) : fifthPhase s := by
  simp only [beforeFive,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at before
  rcases before with stable | ⟨prior,⟨⟨k,x⟩,mem,h,good⟩⟩
  · exact (e.unchanged stable).symm.trans phase
  change k = "phase" at h
  subst k
  obtain ⟨mid,ids,prep,d⟩ := Rule.Source.layer full e.mem e.run e.bound mem
  obtain ⟨v,read,after⟩ := d.after _ _ mem
  have eq : v = .key "文本" "5" := Option.some.inj (after.symm.trans phase)
  subst v
  have raw := existing_prior good read
  rw [Rule.Source.view,restrict,visible_lookup (show grant program.schema 310 .now "phase" =
    some Casting.textT by decide +kernel),d.priorField _ prior] at raw
  exact raw

theorem exit_six (e : Transit s t l n env g out)
    (full : Complete program.schema (snapshot s)) (phase : fifthPhase t)
    (cond : Friendly.Evidence.Phase.starts Round.isEnd g = true)
    (written : Rule.Source.has n.node "phase" takeSix = true) : False := by
  obtain ⟨_,_,_,_,read,look⟩ := Rule.Source.committed full e.mem e.run e.bound written
  have hit := Friendly.Evidence.Phase.starts_yes cond e.guard
  have fixed : ∀ mid, eval program.library mid (env ++ n.env) Round.isEnd = .ok (.b true) := by
    intro mid
    simpa only [Round.isEnd,Flow.x,E.first,E.eq,txt,E.key,Casting.v,eval.eq_5,eval.eq_4,
      eval.eq_2,eval.eq_1] using hit
  rw [takeSix,Death.eval_cond (fixed _),if_pos rfl,txt,E.key,eval.eq_1] at read
  cases read
  exact (by decide : "6" ≠ "5") (V.key.inj (Option.some.inj (look.symm.trans phase))).2

theorem wrong_phase (e : Transit s t l n env g out) (phase : fifthPhase s)
    {k} (different : k ≠ "5")
    (cond : Friendly.Evidence.Phase.ends ((f "phase").eq (txt k)) g = true) : False := by
  obtain ⟨_,left,right⟩ := equal_values (Friendly.Evidence.Phase.ends_yes cond e.guard)
  rw [field_now ((phase_at e.mem).trans phase)] at left
  rw [txt,E.key,eval.eq_1] at right
  exact different (V.key.inj (Except.ok.inj (right.trans left.symm))).2

theorem fifth_stage_next (e : Transit s t l n env g out)
    (verified : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (phase : fifthPhase t) (fs : FSCore s.now)
    (previous : fifthPhase s → FifthStage s n.node.key)
    {k} (dest : t.pc = pcAt k) : FifthStage t k := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp fifthGraph _ e.mem) (g,out) e.entry
  rw [e.jump dest] at check
  simp only [fifthControl,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true,
    List.contains_iff_mem] at check
  rcases check with (entry|early) | ⟨before,restriction⟩
  · subst k
    exact ⟨by decide,fun member => False.elim ((by decide : "五强制" ∉ activeRegion) member)⟩
  · exact False.elim (restored_earlier e phase early)
  have held := phase_prior e full phase before
  obtain ⟨inside,safe⟩ := previous held
  have route : fifthRoute n.node g k = true := restriction.resolve_left (by simpa using inside)
  simp only [fifthRoute,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,
    Bool.not_eq_true] at route
  obtain ⟨can,mark⟩ := route
  refine ⟨?_,fun act => ?_⟩
  · rcases can with (((member|six)|nine)|⟨cond,w⟩)|⟨penalty,gift⟩
    · exact member
    · exact False.elim (wrong_phase e held (by decide) six)
    · exact False.elim (wrong_phase e held (by decide) nine)
    · exact False.elim (exit_six e full phase cond w)
    have same : (view n.node.point s).now.lookup "activeUse" = s.now.lookup "activeUse" := by
      rw [any_view e.mem]
      exact window (t:=.opt useT) (by decide +kernel)
    rcases gift with branch|guard
    · exact False.elim (denied_gift (safe penalty) same branch e.guard)
    · exact False.elim (denied_gift (safe penalty) same guard e.active)
  · rcases mark with (impossible|⟨start,final⟩)|⟨area,fixed⟩
    · exact False.elim ((by simpa using impossible : k ∉ activeRegion) act)
    · exact safe_pending (gift_at_five verified full fs
        (e.pc.trans (congrArg pcAt start)) e.raw (dest.trans (congrArg pcAt final)))
    · exact response_or_keep e.run e.bound e.mem (by simpa using fixed) (safe area)

theorem FSCore.before {s t l} (h : FSCore t.now) (edge : step program s l = .ok t) : FSCore s.now := by
  have x := Invariant.write_locked (p := program) (Invariant.no_config_write _ _ "x" (by decide)) edge
  have y := Invariant.write_locked (p := program) (Invariant.no_config_write _ _ "y" (by decide)) edge
  have m := Invariant.write_locked (p := program) (Invariant.no_config_write _ _ "m" (by decide)) edge
  unfold FSCore FSSelection at *
  simpa only [Invariant.items,x,y,m] using h

theorem fifth_stage {c first s k} (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first) (reach : Reach program first s)
    (fs : FSCore s.now) (phase : fifthPhase s) (dest : s.pc = pcAt k) : FifthStage s k := by
  induction reach generalizing k with
  | initial =>
    have eq := same_pc (dest.symm.trans (Finale.initial_control init).2)
    subst k
    exact ⟨by decide,fun member => False.elim ((by decide : "首队长" ∉ activeRegion) member)⟩
  | @extend s t l prev edge ih =>
    obtain ⟨_,_,_,_,e⟩ := transit verified init prev edge
    exact fifth_stage_next e verified (Invariant.reachable_layout init prev).1 phase (fs.before edge)
      (fun earlier => ih (fs.before edge) earlier e.pc) dest

end Joint.Plot
