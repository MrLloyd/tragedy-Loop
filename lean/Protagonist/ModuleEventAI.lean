import Protagonist.ModuleEventBefore
import Protagonist.ModuleUseOrigin

/-! 303 不从当日日历取当事者。其入边来自 227 的显式 AI 发动，
    沿 203 及异界死时中间步骤追溯到同一个正式友好菜单。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event Rule.Event.Evidence SlotRelation CastStage Real
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {m k : String} {P : String → Prop}

open Rule.Source Rule.Progress Rule.Space

variable {φ : V → Prop} {expr : E} {rs : List Recipe} {f : Formula}

open Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift Notice.Use

def remainder := ["友好后段","异界复活","异界提交","异界死时",
  "异界死时提交","异界死时尾","异界死时再","友好续行"]

def aiTest := both (no (both (explicit "妹妹") (no (empty visibleMenu)))) (explicit "AI")
def aiGate (n : Node) (g : E) : Rule.Space.Cost.Target → Bool
  | .jump k => (!remainder.contains k || (stableField n "activeUse" &&
      (remainder.contains n.key || n.key == "友好提交" || n.key == "友好发动"))) &&
      (k != "七调用" || (n.key == "友好续行" && sameE g aiTest))
  | _ => true

theorem ai_paths : Round.program.nodes.all fun n =>
    n.effect.exits.all fun p => aiGate n p.1 (target p.2) := by decide +kernel

theorem retained {j} (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) {k : String} (pc : s.pc = pcAt k)
    (mem : k ∈ remainder) : Gift.Valid s (Grant root) := by
  induction reach generalizing k with
  | initial =>
    rw [←same_pc ((Finale.initial_control init).2.symm.trans pc)] at mem
    exact False.elim ((by decide : "首队长" ∉ remainder) mem)
  | @extend s t l prev edge ih =>
    obtain ⟨n,_,g,dest,e⟩ := transit Invariant.installed_verify init prev edge
    have good := List.all_eq_true.mp (List.all_eq_true.mp ai_paths _ e.mem) (g,dest) e.entry
    rw [e.jump pc,aiGate] at good
    have first := (Bool.and_eq_true_iff.mp good).1
    simp only [List.contains_iff_mem.mpr mem,Bool.not_true,Bool.false_or,List.contains_iff_mem,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at first
    have prior : Gift.Valid s (Grant root) := by
      rcases first.2 with (back|key)|key
      · exact ih e.pc back
      · exact Notice.Use.committed init prev (e.pc.trans (congrArg pcAt key))
      · exact Notice.Use.approved init prev (e.pc.trans (congrArg pcAt key))
    intro x hit
    rw [e.unchanged first.1] at hit
    exact prior _ hit

theorem invoked (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root s) (pc : s.pc = pcAt "七调用") : host "AI" ∈ g.names := by
  cases reach with
  | initial => exact False.elim ((by decide : "首队长" ≠ "七调用")
      (same_pc ((Finale.initial_control init.1).2.symm.trans pc)))
  | @extend s t l prev edge =>
    obtain ⟨n,env,g,dest,e⟩ := transit Invariant.installed_verify init.1 prev edge
    have good := List.all_eq_true.mp (List.all_eq_true.mp ai_paths _ e.mem) (g,dest) e.entry
    rw [e.jump pc,aiGate] at good
    have second := (Bool.and_eq_true_iff.mp good).2
    simp only [bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at second
    have guard := e.guard
    rw [sameE_eq second.2,aiTest,both] at guard
    rcases Event.Bound.cond_result guard with ai|bad
    case inr => rw [E.b,eval.eq_1] at bad;cases bad
    rw [Rule.Progress.view,Source.actual_view e.mem] at ai
    have permit : grant Round.program.schema 310 .now "activeUse" = some (.opt useT) := by decide +kernel
    obtain ⟨val,m,ty⟩ := Rule.Progress.state_read (Invariant.reachable_layout init.1 prev).1 permit
    have access : (Source.view (snapshot s)).now.lookup "activeUse" = s.now.lookup "activeUse" :=
      visible_lookup permit _
    obtain ⟨z,later,ps,who⟩ := Notice.Use.stamp (i:=1) (by decide) ai ⟨_,access.trans m,ty⟩
    have valid := retained init.1 prev (e.pc.trans (congrArg pcAt second.1)) (by decide)
    exact Grant.actor dec init (valid _ (access.symm.trans who)) (by decide)

end Joint.ModuleSupport.Origin.Track
