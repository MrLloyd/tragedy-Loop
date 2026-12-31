import Protagonist.ModuleEventOpening
import Protagonist.ModuleRoundSeats
import Protagonist.ModulePlacedReset

/-! 同一第七阶段从七事件开始。301 以后的同相轨迹即使经过与 AI 共用的控制地址，也不能回到七事件或进入七调用。 -/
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


def points : List Nat := [301,302,310,311,312,313,314,315,316,317,318,58,44,41,42,43,45]

def initialGate (n : Node) (g : E) : Rule.Space.Cost.Target → Bool
  | .jump k => k != "七事件" ||
    (n.key == "六友好" && singleWrite n "phase" Friendly.sixPhase && sameE g (gate6 false))
  | _ => true

theorem incoming : program.nodes.all fun n =>
    n.effect.exits.all (fun x => initialGate n x.1 (target x.2)) := by decide +kernel

theorem stages : program.nodes.all fun n =>
    !seventh.contains n.key || n.key == "七事件" ||
      (points.contains n.point && n.point != 301) := by decide +kernel

theorem entrance {row gate out} (tr : Transit s u l n row gate out)
    (pc : u.pc = pcAt "七事件") :
    s.pc = pcAt "六友好" ∧ u.now.lookup "phase" = some (.key "文本" "7") := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp incoming _ tr.mem) (gate,out) tr.entry
  rw [tr.jump pc] at test
  simp only [initialGate,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at test
  exact ⟨tr.pc.trans (congrArg pcAt test.1.1),sixth_out tr test.1.2 test.2⟩

theorem seven (init : Flow.beginGame program extra j = .ok root)
    (pre : Reach program root s) (pc : s.pc = pcAt "七事件") :
    s.now.lookup "phase" = some (.key "文本" "7") := by
  cases pre with
  | initial => rw [Friendly.Evidence.initial_pc init] at pc; exact False.elim ((by decide : "首队长" ≠ "七事件") (same_pc pc))
  | extend before edge =>
    obtain ⟨_,_,_,_,tr⟩ := transit Invariant.installed_verify init before edge
    exact (entrance tr pc).2

theorem separate (init : Flow.beginGame program extra j = .ok root)
    (pre : Reach program root s) (phase : s.now.lookup "phase" = some (.key "文本" "7"))
    (edge : step program s l = .ok u) : u.pc ≠ pcAt "七事件" := by
  intro pc
  obtain ⟨_,_,_,_,tr⟩ := transit Invariant.installed_verify init pre edge
  have six := at_six Invariant.installed_verify init pre (entrance tr pc).1
  rw [six] at phase; simp at phase

theorem announced (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (init : Flow.beginGame program extra j = .ok root) :
    s.now.lookup "phase" = some (.key "文本" "7") ∧
    u.now.lookup "phase" = some (.key "文本" "7") ∧ u.pc ≠ pcAt "七事件" := by
  have info := seven init h.pre ((pc_key init h.pre h.norm).trans (congrArg pcAt h.inputs.1))
  exact ⟨info,h.kept.trans info,separate init h.pre info (edge_iff.mpr ⟨_,h.norm,h.legal,h.edge⟩)⟩

structure Within (root s : State) : Prop where
  prev : Reach program root s
  seven : s.now.lookup "phase" = some (.key "文本" "7")
  later : s.pc ≠ pcAt "七事件"

theorem Within.step (h : Within root s)
    (init : Flow.beginGame program extra j = .ok root)
    (act : ActualStep s u n l ms) :
    n.node.key ∈ seventh ∧ n.node.key ≠ "七事件" ∧ n.node.point ∈ points ∧ n.node.point ≠ 301 := by
  obtain ⟨_,_,_,tr⟩ := act.transit init h.prev
  have valid := phase_seven init h.prev h.seven tr.pc
  have late : n.node.key ≠ "七事件" := fun eq => h.later (tr.pc.trans (congrArg pcAt eq))
  have test := List.all_eq_true.mp stages _ tr.mem
  rw [List.contains_iff_mem.mpr valid,Bool.not_true,Bool.false_or,beq_eq_false_iff_ne.mpr late,
    Bool.false_or] at test
  exact ⟨valid,late,List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp test).1,
    bne_iff_ne.mp (Bool.and_eq_true_iff.mp test).2⟩

theorem Within.last (h : Within root s)
    (init : Flow.beginGame program extra j = .ok root) (safe : Intact root) (seat : a ∈ who)
    (path : Trace a s u middle) (kept : Unchanged middle) : Within root u := by
  induction path with
  | nil => exact h
  | next path hop ih =>
    have before := ih (fun _ mem => kept _ (List.mem_append_left _ mem))
    obtain ⟨_,edge⟩ := hop.real
    have prev := Reach.extend before.prev edge
    refine ⟨prev,?_,separate init before.prev before.seven edge⟩
    rw [panel_phase init prev seat safe,hop.chain.same (fun _ mem => kept _ (List.mem_append_right _ mem)),
      ← panel_phase init before.prev seat safe]
    exact before.seven

end Joint.ModuleSupport.Origin.Incident
