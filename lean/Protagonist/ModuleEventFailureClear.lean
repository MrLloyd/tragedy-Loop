import Protagonist.ModuleEndDemandPath
import Protagonist.ModuleEventOriginKeys

/-! 六友好入口的实际守卫排除了旧有要求。200 的换相和 301 的公告
    不会把此前任何公开失败或主死带进本次七阶段。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace EventFailure
open Prior Origin.Incident
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {note key actor : String} {middle late : List Read}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


def gate := both (empty (E.call "LL.验锁" (f "phase"))) (no Stock.anyDemand)
def sixRoute (n : Node) (g : E) : Rule.Space.Cost.Target → Bool
  | .jump k => k != "六友好" || (stableField n "demands" &&
      Friendly.Evidence.Phase.starts gate g)
  | _ => true

theorem six_routes : Round.program.nodes.all (fun n =>
    n.effect.exits.all fun p => sixRoute n p.1 (target p.2)) := by decide +kernel

theorem at_six (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (pc : t.pc = pcAt "六友好") :
    Invariant.items t.now "demands" = [] := by
  cases reach with
  | initial =>
    have bad := same_pc ((Finale.initial_control init).2.symm.trans pc)
    contradiction
  | @extend s t l prev edge =>
    obtain ⟨n,_,g,out,tr⟩ := transit Invariant.installed_verify init prev edge
    have cert := List.all_eq_true.mp (List.all_eq_true.mp six_routes _ tr.mem) (g,out) tr.entry
    rw [tr.jump pc,sixRoute,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at cert
    have no := (checked_both (Friendly.Evidence.Phase.starts_yes cert.2 tr.guard)).2
    have off := flip_exact (b := Stock.anyDemand) (.inl rfl) no
    have clear := flip_exact (b := empty (f "demands")) (.inl rfl) off
    obtain ⟨_,_,read⟩ := Finale.Answers.empty_run clear
    rw [f,eval.eq_3,readAt] at read
    have atField := need_hit read
    rw [any_view tr.mem,window (t := seqT Casting.textT) (by decide +kernel)] at atField
    rw [Invariant.items,tr.unchanged cert.1,atField]

theorem six_writes : Round.program.nodes.all (fun n =>
    (n.key != "六友好" || exitOnly n) && (n.point != 301 || stableField n "demands")) :=
  by decide +kernel

def clear (s : State) := ¬demand s.now "主人公死亡" ∧ ¬demand s.now "失败"

theorem entered (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (pc : t.pc = pcAt "七事件") : clear t := by
  cases reach with
  | initial =>
    have bad := same_pc ((Finale.initial_control init).2.symm.trans pc)
    contradiction
  | @extend s t l prev edge =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨_,_,_,tr⟩ := act.transit init prev
    have atSix := (Incident.entrance tr pc).1
    have stable := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp six_writes _ tr.mem)).1
    rw [same_pc (tr.pc.symm.trans atSix),bne_self_eq_false,Bool.false_or] at stable
    obtain ⟨_,_,_,_,_,_,h⟩ := from_step init prev act.norm act.lab act.sent
    have eq {k : String} := exit_preserved (k:=k) init prev act h stable
    rw [clear,eq (.inl rfl),eq (.inr rfl)]
    simp [demand,at_six init prev atSix]

theorem began (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (head : Announcement d root t a e s u n l ms env mid raw old post wire) : clear u := by
  have act : ActualStep s u n l ms := ⟨head.norm,head.legal,head.edge,head.sent⟩
  obtain ⟨_,_,_,tr⟩ := act.transit init head.pre
  have start := entered init head.pre (tr.pc.trans (congrArg pcAt head.inputs.1))
  have stable := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp six_writes _ tr.mem)).2
  rw [head.point,bne_self_eq_false,Bool.false_or] at stable
  simpa only [clear,demand,Invariant.items,tr.unchanged stable] using start

end EventFailure

end Joint.ModuleSupport.Delta
