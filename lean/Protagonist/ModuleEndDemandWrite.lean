import Protagonist.ModuleEndDemandReceipt

/-! 换相的追加项保留失败、主死两种旧要求。G3 若未留下主死要求，
    则原盘也没有，中盘的主死位必须为假，且本步未引入失败。 -/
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


def critical (k : String) := k = "主人公死亡" ∨ k = "失败"

theorem preserved (sys : system s snap) (label : k ≠ title)
    (run : eval lib snap env (addReason title) = .ok val)
    (put : t.now.lookup "demands" = some val) :
    demand t.now k ↔ demand s.now k := by
  obtain ⟨same,xs,old⟩ := sys
  rw [addReason,E.cat,eval.eq_5,field_now (same.trans old),Flow.grantOne,E.one,eval.eq_4,
    txt,E.key,eval.eq_1] at run
  cases run
  simp [demand,Invariant.items,put,old,V.pack,arrange,label]

theorem passed (sys : system s snap)
    (run : eval lib snap env (f "demands") = .ok val)
    (put : t.now.lookup "demands" = some val) :
    t.now.lookup "demands" = s.now.lookup "demands" := by
  rw [field_now (sys.1.trans sys.2.choose_spec)] at run
  cases run; exact put.trans sys.2.choose_spec.symm

theorem exit_preserved (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s) (act : ActualStep s t n l ms)
    (h : FromStep s n l ms env mid raw old post wire)
    (exit : exitOnly n.node = true) (kind : critical k) :
    demand t.now k ↔ demand s.now k := by
  obtain ⟨_,_,_,tr⟩ := act.transit init prev
  simp only [exitOnly,Bool.or_eq_true,Bool.and_eq_true] at exit
  rcases exit.2 with stable|⟨pre,write⟩
  · rw [demand,demand,Invariant.items,Invariant.items,tr.unchanged stable]
  have before := sync init prev h pre
  have unchanged {g} (write : containsWrite n.node.effect.patch "demands" (stopEntry g) = true) :
      demand t.now k ↔ demand s.now k := by
    obtain ⟨_,run,look⟩ := patch_at h act.ran (containsWrite_mem write)
    rcases or_cond run with ⟨_,yes⟩|⟨_,no⟩
    · exact preserved before (by rcases kind with rfl|rfl <;> decide) yes look
    rw [demand,demand,Invariant.items,Invariant.items,passed before no look]
  rcases write with (final|event)|six
  · obtain ⟨_,run,look⟩ := patch_at h act.ran (containsWrite_mem final)
    exact preserved before (by rcases kind with rfl|rfl <;> decide) run look
  · exact unchanged event
  · exact unchanged six

open Rule.Friendly.Evidence
def masterDef := pureDef "G3.要求" (seqT Casting.textT) Death.demandsAfter
def masterLib := after Round.program.library masterDef.key
theorem master_link : locate masterDef.key Round.program.library = some (masterDef,masterLib) := rfl

theorem master_write (sys : system s snap)
    (run : eval Round.program.library snap env (Casting.expr "G3.要求") = .ok val)
    (put : t.now.lookup "demands" = some val) (no : ¬demand t.now "主人公死亡") :
    ¬demand s.now "主人公死亡" ∧ ¬danger snap ∧ (demand t.now "失败" → demand s.now "失败") := by
  obtain ⟨x,_,entry⟩ := extracted master_link run
  change eval masterLib snap [(masterDef.arg,x)] Death.demandsAfter = .ok val at entry
  rcases or_cond entry with ⟨_,yes⟩|⟨off,skip⟩
  · obtain ⟨_,xs,old⟩ := sys
    rw [E.cat,eval.eq_5,field_now (‹snap.now.lookup "demands" = _›.trans old),Death.words,
      eval.eq_1] at yes
    cases yes
    exact False.elim (no (by simp [demand,Invariant.items,put,V.pack,arrange]))
  have same := passed sys skip put
  have identical (k) : demand t.now k ↔ demand s.now k := by
    rw [demand,demand,Invariant.items,Invariant.items,same]
  have clear := mt (identical "主人公死亡").mpr no
  refine ⟨clear,?_,(identical "失败").mp⟩
  intro hit
  have absent : demand s.now "主人公死亡" ↔ false = true := by simp [clear]
  have check : eval masterLib snap [(masterDef.arg,x)] Death.freshHero = .ok (.b true) :=
    and_eval (danger_true hit) (Death.eval_at_un .not (sys.read _ absent))
  rw [check] at off;cases off

end Prior

end Joint.ModuleSupport.Delta
