import Protagonist.ModuleEndDemandAction
import Protagonist.ModuleEventUnhurt

/-! 真实 108 的入边必须按能力守卫，从同一声明取 askFailure 和
    deathRequests 两个投影。二者在同一中盘、同一环境求值。 -/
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


namespace Prior
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


def asked := E.cond Round.isAct sourcePair.second (f "askFailure")

def actRoute (n : Node) (guard : E) : Rule.Space.Cost.Target → Bool
  | .jump k => k != "任意提交" || (sameE guard Round.isAct &&
      containsWrite n.effect.patch "askFailure" asked &&
      (containsWrite n.effect.patch "deathRequests" actionFive ||
       containsWrite n.effect.patch "deathRequests" actionNine))
  | _ => true

theorem sources : Round.program.nodes.all (fun n => n.effect.exits.all fun x =>
    actRoute n x.1 (target x.2)) = true := by decide +kernel

theorem action_requested (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (pc : t.pc = pcAt "任意提交")
    (yes : t.now.lookup "askFailure" = some (.b true)) :
    t.now.lookup "deathRequests" = some release := by
  cases reach with
  | initial =>
    have bad := same_pc ((Finale.initial_control init).2.symm.trans pc)
    contradiction
  | @extend s t l before edge =>
    obtain ⟨n,env,g,out,e⟩ := transit Invariant.installed_verify init before edge
    have ok := List.all_eq_true.mp (List.all_eq_true.mp sources _ e.mem) (g,out) e.entry
    rw [e.jump pc,actRoute,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.and_eq_true,
      Bool.or_eq_true] at ok
    dsimp only at ok
    have guard := e.guard
    rw [sameE_eq ok.1.1] at guard
    obtain ⟨_,z,_,prep,put,read,look⟩ := commit_lookup e.run e.bound (containsWrite_mem ok.1.2)
    rw [yes] at look;cases look
    have same := act_fixed Round.program.library (Rule.Progress.view n.node.point s)
      (restrict Round.program.schema n.node.point z) (env ++ n.env)
    rw [same] at guard
    rw [asked,Death.eval_cond guard,if_pos rfl] at read
    have write {x : E} (tag : containsWrite n.node.effect.patch "deathRequests" x = true) :
        ∃ val, eval Round.program.library (restrict Round.program.schema n.node.point z)
          (env ++ n.env) x = .ok val ∧ t.now.lookup "deathRequests" = some val := by
      obtain ⟨_,_,_,old,inst,ok,hit⟩ := commit_lookup e.run e.bound (containsWrite_mem tag)
      cases Except.ok.inj (old.symm.trans prep)
      cases Except.ok.inj (inst.symm.trans put)
      exact ⟨_,ok,hit⟩
    rcases ok.2 with five|nine
    · obtain ⟨_,r,h⟩ := write five
      rw [actionFive,Death.eval_cond guard,if_pos rfl] at r
      rw [h,force_empty read r]
    · obtain ⟨_,r,h⟩ := write nine
      rw [actionNine,Death.eval_cond guard,if_pos rfl] at r
      rw [h,force_empty read r]

end Prior

end Joint.ModuleSupport.Delta
