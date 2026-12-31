import Protagonist.ModulePlacedCount

/-! 追溯换相的实际写点。沿任意可达前缀归纳，一次 2 阶段盘差只能来自后手放置。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

def priorPhase (name : String) : E → Bool
  | .lit (.key _ k) => k != name
  | .field .now k => k == "phase"
  | .cond _ a b => priorPhase name a && priorPhase name b
  | _ => false

theorem preserve_phase {name lib snap env x} (valid : priorPhase name x = true)
    (r : eval lib snap env x = .ok (.key "文本" name)) :
    snap.now.lookup "phase" = some (.key "文本" name) := by
  induction x using priorPhase.induct with
  | case1 sort k =>
    rw [eval.eq_1] at r
    cases r
    simp [priorPhase] at valid
  | case2 k =>
    rw [priorPhase,beq_iff_eq] at valid
    subst k
    rw [eval.eq_3,readAt] at r
    exact need_hit r
  | case3 _ _ _ ia ib =>
    rw [priorPhase,Bool.and_eq_true] at valid
    rcases Event.Bound.cond_result r with a|b
    · exact ia valid.1 a
    · exact ib valid.2 b
  | case4 e _ _ _ => rw [priorPhase] at valid <;> first | contradiction | assumption

def beforePhase (name : String) (n : Node) :=
  stableField n "phase" || (Rule.Source.prior n "phase" &&
    n.effect.patch.any fun a => a.1 == "phase" && priorPhase name a.2)

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}

theorem phase_previous (e : Transit s t l n env g out)
    (full : Complete program.schema (snapshot s)) {name}
    (phase : t.now.lookup "phase" = some (.key "文本" name))
    (before : beforePhase name n.node = true) :
    s.now.lookup "phase" = some (.key "文本" name) := by
  simp only [beforePhase,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at before
  rcases before with stable | ⟨prior,⟨⟨k,x⟩,mem,h,good⟩⟩
  · exact (e.unchanged stable).symm.trans phase
  change k = "phase" at h
  subst k
  obtain ⟨mid,ids,prep,d⟩ := Rule.Source.layer full e.mem e.run e.bound mem
  obtain ⟨v,read,after⟩ := d.after _ _ mem
  have eq : v = .key "文本" name := Option.some.inj (after.symm.trans phase)
  subst v
  have raw := preserve_phase good read
  rw [Rule.Source.view,restrict,visible_lookup (show grant program.schema 310 .now "phase" =
    some Casting.textT by decide +kernel),d.priorField _ prior] at raw
  exact raw

def onlyJ (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump key => key == "后手放置" || preReset n "phase" (.key "文本" "轮初") ||
    Rule.Source.has n "phase" (txt "3") || (n.key != "后手放置" && beforePhase "2" n)
  | _ => true

theorem atTwo : program.nodes.all (fun n =>
    n.effect.exits.all (fun p => onlyJ n (target p.2))) = true := by decide +kernel

theorem phase_two {j first k}
    (init : Flow.beginGame program extra j = .ok first) (reach : Reach program first s)
    (phase : s.now.lookup "phase" = some (.key "文本" "2"))
    (pc : s.pc = pcAt k) : k = "后手放置" := by
  induction reach generalizing k with
  | initial =>
    have eq := (initial_time init).2.2.symm.trans phase
    exact False.elim ((by decide : "开局" ≠ "2") (V.key.inj (Option.some.inj eq)).2)
  | @extend s t l prev edge ih =>
    obtain ⟨n,env,g,out,e⟩ := transit Invariant.installed_verify init prev edge
    have check := List.all_eq_true.mp (List.all_eq_true.mp atTwo _ e.mem) (g,out) e.entry
    rw [e.jump pc] at check
    simp only [onlyJ,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne] at check
    have full := (Invariant.reachable_layout init prev).1
    rcases check with ((hit|earlier)|after)|⟨ne,before⟩
    · exact hit
    · exact False.elim ((by decide : "轮初" ≠ "2")
        (V.key.inj (Option.some.inj ((cleared e.run earlier).symm.trans phase))).2)
    · obtain ⟨_,_,_,_,read,look⟩ := Rule.Source.committed full e.mem e.run e.bound after
      rw [txt,E.key,eval.eq_1] at read
      cases read
      exact False.elim ((by decide : "3" ≠ "2")
        (V.key.inj (Option.some.inj (look.symm.trans phase))).2)
    · exact False.elim (ne (ih (phase_previous e full phase before) e.pc))

end Joint.ModuleSupport.Delta
