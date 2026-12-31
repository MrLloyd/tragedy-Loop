import Protagonist.ModuleEventFailureWitness

/-! 311 写入来源以后，允许死时选择、显式提交或自动提交。
    该来源在实际死时提交前不得越过七阶段出口。 -/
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


def pending (s : State) := fatal s ∧ ∃ k ∈ touched, s.pc = pcAt k

def localEdge (n : Node) (dst : Rule.Space.Cost.Target) :=
  let pendingTo := match dst with
    | .jump k => touched.contains k
    | _ => false
  (n.point == 311 || !pendingTo || (touched.contains n.key &&
    !onTrigger n && stableField n "deathOrigins")) &&
  (!touched.contains n.key || onTrigger n || (pendingTo && stableField n "deathOrigins"))

def passive (n : Node) := !Tagged.allowed n.point "失败" ||
  Tagged.clean 0 (fun _ => false) false none n.effect.messages

def shape (n : Node) := !points.contains n.point ||
  (n.effect.exits.all (fun e => localEdge n (target e.2)) &&
   (n.point != 311 || !touched.contains n.key) &&
   (n.point == 311 || n.point == 42 || stableField n "dead") &&
   (n.point == 311 || n.point == 42 || onTrigger n || exitOnly n) &&
   (onTrigger n || passive n) &&
   (!onTrigger n || !Tagged.allowed n.point "主人公死亡") &&
   (stableField n "phase" || (!touched.contains n.key && !onTrigger n &&
      !Tagged.allowed n.point "主人公死亡" && stableField n "dead" && passive n)))

theorem shapes : Round.program.nodes.all shape := by decide +kernel

theorem at_point (mem : n.node ∈ Round.program.nodes) (inPhase : n.node.point ∈ points) :
    n.node.effect.exits.all (fun e => localEdge n.node (target e.2)) = true ∧
    (n.node.point = 311 → n.node.key ∉ touched) ∧
    ((n.node.point = 311 ∨ n.node.point = 42) ∨ stableField n.node "dead" = true) ∧
    (((n.node.point = 311 ∨ n.node.point = 42) ∨ onTrigger n.node = true) ∨ exitOnly n.node = true) ∧
    (onTrigger n.node = true ∨ passive n.node = true) ∧
    (onTrigger n.node = true → Tagged.allowed n.node.point "主人公死亡" ≠ true) ∧
    (stableField n.node "phase" = true ∨ n.node.key ∉ touched ∧ onTrigger n.node ≠ true ∧
      Tagged.allowed n.node.point "主人公死亡" ≠ true ∧ stableField n.node "dead" = true ∧
      passive n.node = true) := by
  have check := List.all_eq_true.mp shapes _ mem
  rw [shape,List.contains_iff_mem.mpr inPhase,Bool.not_true,Bool.false_or] at check
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    bne_iff_ne,beq_iff_eq,ne_eq,List.contains_iff_mem] at check
  obtain ⟨⟨⟨⟨⟨⟨edges,early⟩,dead⟩,seen⟩,post⟩,trigger⟩,exit⟩ := check
  refine ⟨edges,fun pt => early.resolve_left (not_not_intro pt),dead,seen,post,
    fun pt => trigger.resolve_left (not_not_intro pt),?_⟩
  exact exit.imp_right fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨a,b,c,d,e⟩

theorem at_wait {gate dest} (tr : Transit s t l n env gate dest)
    (inPhase : n.node.point ∈ points) :
    (pending t → n.node.point = 311 ∨ pending s ∧ onTrigger n.node ≠ true) ∧
    (pending s → onTrigger n.node = true ∨ pending t) := by
  have result := List.all_eq_true.mp (at_point tr.mem inPhase).1 (gate,dest) tr.entry
  unfold localEdge at result
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    beq_iff_eq,ne_eq,List.contains_iff_mem] at result
  constructor
  · rintro ⟨yes,k,member,pc⟩
    rw [tr.jump pc] at result
    simp only [List.contains_iff_mem,member,not_true_eq_false,or_false] at result
    rcases result.1 with pt|⟨⟨inside,no⟩,unchanged⟩
    · exact .inl pt
    rw [fatal,Invariant.items,tr.unchanged unchanged] at yes
    exact .inr ⟨⟨yes,_,inside,tr.pc⟩,no⟩
  · rintro ⟨yes,k,member,pc⟩
    rw [same_pc (pc.symm.trans tr.pc)] at member
    rcases result.2 with (bad|done)|⟨next,unchanged⟩
    · contradiction
    · exact .inl done
    refine .inr ⟨by rw [fatal,Invariant.items,tr.unchanged unchanged];exact yes,?_⟩
    split at next <;> try contradiction
    rename_i k eq
    exact ⟨k,List.contains_iff_mem.mp next,tr.link eq⟩

end EventFailure

end Joint.ModuleSupport.Delta
