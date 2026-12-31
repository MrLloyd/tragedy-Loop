import Protagonist.ModuleRoundReason
import Protagonist.ModuleEventScoped

/-! 真正作用于 310 的“遗言”必须来自本轮 301 或 303。
    逐段推进所插入的二级事件全在该来源域之外。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}

open Origin.Track
variable {k : String} {c : Context}
def stages := ["七虚位"] ++ (List.range Event.stageCount).flatMap fun i =>
  let death := Event.address "七死时" i
  [Event.address "七段" i,Event.address "七提交" i,death,death ++ "提交",
    death ++ "尾",death ++ "再",Event.address "七返回" i,Event.address "七续" i]

def gate (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump target => !stages.contains target || (stableField n "loop" &&
    ((n.key == "七事件" && n.point == 301) || n.key == "七调用" ||
      (stages.contains n.key && (stableField n "eventTracks" ||
       (List.range Event.stageCount).any fun i => n.key == Event.address "七段" i))))
  | _ => true

theorem paths : program.nodes.all fun n => n.effect.exits.all fun q =>
    gate n (target q.2) := by decide +kernel

theorem no_indirect : Closed NoWill := by
  intro a b mem _
  have bad : b ∈ Event.callTargets := List.mem_map.mpr ⟨_,mem,rfl⟩
  exact ⟨fun h => (by decide : "AHR.E10" ∉ Event.callTargets) (h ▸ bad),
    fun h => (by decide : "LL.E10" ∉ Event.callTargets) (h ▸ bad)⟩

def BeginReason (root t : State) (c : Context) (z : Seed) : Prop :=
  ∀ ⦃s u n l ms⦄, Reach program root s → ActualStep s u n l ms → Reach program u t →
    ((n.node.key = "七事件" ∧ n.node.point = 301) ∨ n.node.key = "七调用") →
    ¬ Track.Stored NoWill u.now → Reason c z (loopN s + 1)

theorem tracked (init : Flow.beginGame program extra j = .ok root)
    (start : BeginReason root t c z)
    (prev : Reach program root u) (rest : Reach program u t)
    (pc : u.pc = pcAt k) (member : k ∈ stages)
    (live : ¬ Track.Stored NoWill u.now) : Reason c z (loopN u + 1) := by
  induction prev generalizing k with
  | initial =>
    rw [← same_pc ((Finale.initial_control init).2.symm.trans pc)] at member
    exact False.elim ((by decide : "首队长" ∉ stages) member)
  | @extend s u l prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨_,g,out,leg⟩ := act.transit init prev
    have shape := List.all_eq_true.mp (List.all_eq_true.mp paths _ leg.mem) (g,out) leg.entry
    rw [leg.jump pc] at shape
    simp only [gate,List.contains_iff_mem,member,Bool.not_eq_true',Bool.eq_false_iff,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.mem_range] at shape
    have holds := shape.resolve_left (fun h => h (List.contains_iff_mem.mpr member))
    have same : loopN u = loopN s := by simp only [loopN,Invariant.nat,leg.unchanged holds.1]
    rw [same]
    rcases holds.2 with origin|⟨early,carry⟩
    · exact start prev act rest origin live
    apply ih (follow (.extend .initial edge) rest) leg.pc early
    intro onboard
    apply live
    rcases carry with keep|⟨i,hi,key⟩
    · obtain ⟨_,read,done⟩ := onboard
      exact ⟨_,(leg.unchanged keep).trans read,done⟩
    · exact advance no_indirect onboard act.ran leg.mem key hi

theorem causal (init : Flow.beginGame program extra j = .ok root)
    (start : BeginReason root t c z) : Originates root t c z := by
  intro s u n l env g dest h rest live
  have all : Track.selections.all fun k => stages.contains k := by decide +kernel
  have early := List.contains_iff_mem.mp (List.all_eq_true.mp all _ h.chosen)
  have pass : program.nodes.all fun n => !stages.contains n.key || stableField n "loop" := by decide +kernel
  have kept := List.all_eq_true.mp pass _ h.actual.mem
  rw [List.contains_iff_mem.mpr early,Bool.not_true,Bool.false_or] at kept
  have same : loopN u = loopN s := by simp only [loopN,Invariant.nat,h.actual.unchanged kept]
  rw [same]
  exact tracked init start h.prev (follow (.extend .initial h.actual.raw) rest) h.actual.pc early live


end Joint.ModuleSupport.Delta.StartRound
