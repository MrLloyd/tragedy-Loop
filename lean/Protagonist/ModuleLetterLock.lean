import Protagonist.ModuleTagPoint
import Rules.ProgressClock

/-! 读到字母之后不能再抽第二次。即便带手下在换轮时再次经过初区选择，
    分流已严格增加轮次，进入字母的原守卫在此处必假。 -/
namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Casting Rule.Event.Evidence
open Joint.ModuleSupport.Origin
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {j : Lean.Json} {root s t u : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {r : Read}

def locked (s : State) := s.pc ≠ pcAt "首队长" ∧ s.pc ≠ pcAt "轮前" ∧
  s.pc ≠ pcAt "字母" ∧ (s.pc = pcAt "手下初区" → 1 < loopN s)

def route (n : Node) (g : E) : Rule.Space.Cost.Target → Bool
  | .jump k =>
    (k != "首队长") && (k != "轮前" || n.key == "首队长") &&
    (k != "字母" || n.key == "轮前" || (n.key == "手下初区" && sameE g Flow.needDraw &&
      grant Round.program.schema n.point .now "loop" == some .nat)) &&
    (k != "手下初区" || n.key == "轮前" || n.key == "分流")
  | _ => true

theorem routes : Round.program.nodes.all (fun n =>
    n.effect.exits.all fun e => route n e.1 (target e.2)) = true := by decide +kernel

theorem step_lock (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (edge : step Round.program s l = .ok t)
    (prior : locked s) : locked t ∧ t.now.lookup "letters" = s.now.lookup "letters" := by
  obtain ⟨n,env,g,out,tr⟩ := transit Invariant.installed_verify init reach edge
  have full := (Invariant.reachable_layout init reach).1
  have time := (reachable_clock Invariant.installed_verify init reach).1
  have shape := List.all_eq_true.mp (List.all_eq_true.mp routes _ tr.mem) (g,out) tr.entry
  have no1 : n.node.key ≠ "首队长" := fun h => prior.1 (tr.pc.trans (congrArg pcAt h))
  have no2 : n.node.key ≠ "轮前" := fun h => prior.2.1 (tr.pc.trans (congrArg pcAt h))
  have no4 : n.node.key ≠ "字母" := fun h => prior.2.2.1 (tr.pc.trans (congrArg pcAt h))
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro pc
    rw [tr.jump pc] at shape
    simp [route] at shape
  · intro pc
    rw [tr.jump pc] at shape
    simp [route,no1] at shape
  · intro pc
    rw [tr.jump pc] at shape
    simp [route,no2] at shape
    obtain ⟨⟨key,same⟩,allow⟩ := shape
    have gt := prior.2.2.2 (tr.pc.trans (congrArg pcAt key))
    have run := tr.guard
    rw [sameE_eq same,Flow.needDraw] at run
    have eq := (checked_both run).2
    obtain ⟨_,first,last⟩ := equal_values eq
    rw [E.n,eval.eq_1] at last
    cases last
    rw [field_now ((window allow).trans (read_nat full allow))] at first
    have one : loopN s = 1 := V.n.inj (Except.ok.inj first)
    omega
  · intro pc
    rw [tr.jump pc] at shape
    simp [route,no2] at shape
    have advance := (tr.loop_advance full).2.2 (tr.pc.trans (congrArg pcAt shape)) (.inr pc)
    omega
  · have fixed := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp letter_graph _ tr.mem)).1
    exact tr.unchanged ((Bool.or_eq_true_iff.mp fixed).resolve_right (by simp [no4]))

theorem tail (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (start : locked s)
    (path : Reach Round.program s t) :
    Reach Round.program root t ∧ locked t ∧ t.now.lookup "letters" = s.now.lookup "letters" := by
  induction path with
  | initial => exact ⟨reach,start,rfl⟩
  | extend prior next ih =>
    obtain ⟨h,same⟩ := step_lock init ih.1 next ih.2.1
    exact ⟨.extend ih.1 next,h,same.trans ih.2.2⟩

end Joint.ModuleSupport.Letters
