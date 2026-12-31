import Protagonist.ModuleIncidentFields
import Protagonist.ModuleEventUnhurt

/-! 死时四种控制点以及布道者重复选择只能来自同一 311 的真实触发。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

def afterTrigger := after program.library "G4.死时触发"

theorem trigger_link : locate "G4.死时触发" program.library =
    some (pureDef "G4.死时触发" .bit Dusk.triggerNeeded,afterTrigger) := rfl

theorem same_freeze : locate "G3.冻结死亡" afterTrigger = locate "G3.冻结死亡" program.library := rfl

theorem alert (leg : eval program.library snap env (expr "G4.死时触发") = .ok (.b true)) :
    ∃ ys out, eval program.library snap [("_单位",.b true)] (expr "G3.冻结死亡") = .ok (.pair ys out) ∧
      ys ≠ .many .set cardT [] := by
  obtain ⟨arg,first,read⟩ := Friendly.Evidence.extracted trigger_link leg
  rw [E.b,eval.eq_1] at first; cases first
  change eval afterTrigger snap [("_单位",.b true)] Dusk.triggerNeeded = _ at read
  rw [Dusk.triggerNeeded,eval.eq_7] at read
  obtain ⟨x,wait,test⟩ := ok_bind read
  rw [E.first,eval.eq_4] at wait
  obtain ⟨w,freeze,done⟩ := ok_bind wait
  cases w <;> try contradiction
  cases done
  rename_i y
  refine ⟨x,y,?_,?_⟩
  · rw [expr,eval.eq_9,E.b,eval.eq_1] at freeze ⊢
    rw [same_freeze] at freeze
    exact freeze
  intro eq
  cases eq
  simp only [anyOf,Death.originsFor,collect,flat,eval.eq_8,eval.eq_4,Rule.Casting.v,
    eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Bind.bind,Except.bind,
    Pure.pure,Except.pure,Unary.apply,E.empty,eval.eq_1,List.foldlM_nil,E.b] at test
  cases test

end Joint.ModuleSupport.Origin.Incident
