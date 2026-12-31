import Protagonist.ModuleEndDemandJoint

/-! 轮内窗口截至 80 的输入，起点是当轮唯一的复原边。
    此间同一步的所有记录，无论在盘差前后，其循环号均为此次轮号。 -/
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


def outsideWindow := StartRound.outside ++ ["奖励","快照","分流","决战准备","答题","判定"]

def liveEdge (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump k => outsideWindow.contains k || (stableField n "loop" &&
      ((n.key == "复原" && n.point == 6 && preReset n "demands" (.many .seq Casting.textT [])) ||
       (!outsideWindow.contains n.key && n.key != "轮末" && n.key != "复原")))
  | _ => true

theorem live_edges : Round.program.nodes.all fun n =>
  n.effect.exits.all fun e => liveEdge n (target e.2) := by decide +kernel

theorem same_time (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (safe : Intact root) (seat : a ∈ who) (prev : Reach Round.program root s)
    (act : ActualStep s t n l ms) (same : loopN t = loopN s) (mem : b ∈ slice s a ms) :
    b.prior.cycle = loopN t := by
  have first := received_time init (Finale.initial_control init).1 prev seat safe
  have later := received_time init (Finale.initial_control init).1 (.extend prev act.edge) seat safe
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init prev act.norm act.lab act.sent
  rcases (step_clock init prev act.norm act.lab h seat safe _ first).2 _ _ mem with old|new
  · rw [same,loopN,Invariant.nat,first.1,old]
  · rw [loopN,Invariant.nat,later.1,h.recorded act.ran,Received,visible_record,List.foldl_append,new];rfl

theorem in_window {P : State → Prop}
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (pc : t.pc = pcAt k) (inside : k ∉ outsideWindow)
    (start : ∀ ⦃s t n l ms⦄, Reach Round.program root s → ActualStep s t n l ms →
      n.node.key = "复原" → n.node.point = 6 → loopN t = loopN s →
      preReset n.node "demands" (.many .seq Casting.textT []) = true → P t)
    (step : ∀ ⦃s t n l ms⦄, Reach Round.program root s → ActualStep s t n l ms →
      n.node.key ≠ "复原" → n.node.key ≠ "轮末" → loopN t = loopN s → P s → P t) : P t := by
  induction reach generalizing k with
  | initial =>
    rw [same_pc (pc.symm.trans (Finale.initial_control init).2)] at inside
    exact False.elim (inside (by decide))
  | @extend s t l prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨_,g,out,leg⟩ := act.transit init prev
    have ok := List.all_eq_true.mp (List.all_eq_true.mp live_edges _ leg.mem) (g,out) leg.entry
    rw [leg.jump pc,liveEdge] at ok
    simp only [Bool.or_eq_true,List.contains_iff_mem,inside,false_or,Bool.and_eq_true,
      Bool.not_eq_true',Bool.eq_false_iff,bne_iff_ne,beq_iff_eq] at ok
    have time : loopN t = loopN s := by rw [loopN,loopN,Invariant.nat,Invariant.nat,leg.unchanged ok.1]
    rcases ok.2 with ⟨⟨key,pt⟩,reset⟩|⟨⟨known,other⟩,late⟩
    · exact start prev act key pt time reset
    · exact step prev act late other time (ih leg.pc (fun m => known (List.contains_iff_mem.mpr m)))

end Prior

end Joint.ModuleSupport.Delta
