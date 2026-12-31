import Protagonist.ModuleIncidentSilverTail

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

open Delta.StartRound
variable {guard : E} {dest : Exit} {k : String} {ctx : Row}

/-! 原第 41、42 步的要求不会被 G3 覆盖。新增的主死只追加一项。 -/
def wants (s : State) := (Invariant.items s.now "demands").isEmpty = false

def askNow := E.cond (f "eventEnd")
  ((Flow.grantOne (txt "立即结束")).cat (f "demands")) (f "demands")

def consumeEnd (n : Node) := Source.has n "demands" askNow && Source.prior n "eventEnd" &&
  Source.prior n "demands"
def keepEnd (n : Node) := Source.has n "demands" (expr "G3.要求") && Source.prior n "demands"

theorem ask_end (init : Flow.beginGame program extra j = .ok root) (h : Within root s)
    (tr : Transit s t l n env guard dest) (gate : consumeEnd n.node = true)
    (set : s.now.lookup "eventEnd" = some (.b true)) : wants t := by
  simp only [consumeEnd,Bool.and_eq_true] at gate
  have full := (Invariant.reachable_layout init h.prev).1
  obtain ⟨mid,_,val,data,read,post⟩ := Source.committed full tr.mem tr.run tr.bound gate.1.1
  obtain ⟨_,old,ty⟩ := full.1 "demands" _ rfl
  obtain ⟨ys,rfl,_⟩ := typed_many ty
  have flag : (Source.view mid).now.lookup "eventEnd" = some (.b true) :=
    (visible_lookup (by rfl) _).trans ((data.priorField _ gate.1.2).trans set)
  have row : (Source.view mid).now.lookup "demands" = some (.many .seq Casting.textT ys) :=
    (visible_lookup (by rfl) _).trans ((data.priorField _ gate.2).trans old)
  rw [askNow,Death.eval_cond (field_now flag),if_pos rfl,E.cat,eval.eq_5,
    Flow.grantOne,E.one,eval.eq_4,txt,E.key,eval.eq_1,field_now row] at read
  cases read
  rw [wants,Invariant.items,post];rfl

theorem demand_kept (init : Flow.beginGame program extra j = .ok root) (h : Within root s)
    (tr : Transit s t l n env guard dest) (gate : keepEnd n.node = true) (set : wants s) : wants t := by
  obtain ⟨written,prior⟩ := Bool.and_eq_true_iff.mp gate
  have full := (Invariant.reachable_layout init h.prev).1
  obtain ⟨mid,_,val,data,read,post⟩ := Source.committed full tr.mem tr.run tr.bound written
  obtain ⟨_,old,ty⟩ := full.1 "demands" _ rfl
  obtain ⟨ys,rfl,_⟩ := typed_many ty
  change s.now.lookup "demands" = _ at old
  have row : (Source.view mid).now.lookup "demands" = some (.many .seq Casting.textT ys) :=
    (visible_lookup (by rfl) _).trans ((data.priorField _ prior).trans old)
  have formula : Linked program.library "G3.要求" "_单位" Death.demandsAfter := ⟨_,_,rfl,rfl,rfl⟩
  rw [unit_call formula,Death.demandsAfter] at read
  rw [wants,Invariant.items,old] at set
  rw [wants,Invariant.items,post]
  rcases Event.Bound.cond_result read with hit|same
  · rw [E.cat,eval.eq_5,field_now row,Death.words,eval.eq_1] at hit
    cases hit
    cases ys <;> rfl
  · rw [field_now row] at same;cases same
    exact set

def asking := ["事件尾提交","事件尾完成","事件步尾"]
def earlyTerm (k : String) := k != "进入交替" && !asking.contains k

def progressRule (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump k =>
    if n.key == "事件步尾" then tailPoint n
    else if asking.contains n.key then asking.contains k && (stableField n "demands" || keepEnd n)
    else (asking.contains k && consumeEnd n) ||
      (earlyTerm k && (stableField n "eventEnd" || silverCommit n))
  | _ => true

theorem progress_checked : program.nodes.all fun n => !seventh.contains n.key ||
    n.key == "七事件" || n.key == "进入交替" || n.effect.exits.all (fun arc => progressRule n (target arc.2)) :=
  by decide +kernel

theorem first_commit : program.nodes.all fun n => n.key != "七提交" ||
    (silverCommit n && n.effect.exits.all fun arc =>
      match target arc.2 with | .jump k => earlyTerm k | _ => true) := by decide +kernel

end Joint.ModuleSupport.Origin.Incident
