import Protagonist.ModuleEndWmSteps
import Protagonist.ModuleEventFailureWitness

/-! 复原点重置标志但保留 WM 槽值。每条实际增槽边恰有本席可见的上升差分。 -/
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


namespace Rising
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}

open Rule.Friendly Rule.Round

def fixed_on (n : Node) (ks : List String) : Rule.Space.Cost.Target → Bool
  | .jump k => !ks.contains k || stableField n "meter"
  | _ => true
def checks (n : Node) := n.effect.exits.all (fun g =>
  fixed_on n (startKeys ++ ["轮末"]) (target g.2))
def resets (n : Node) := n.key != "复原" ||
  (preReset n "raises" (.b false) && containsWrite n.effect.pre "meter" (Casting.expr "G5.复槽") &&
    !(n.effect.patch.map Prod.fst).contains "meter")


theorem flat_on_entry : program.nodes.all checks := by decide +kernel
theorem reset_shape : program.nodes.all resets := by decide +kernel

theorem reset (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (prev : Reach program root s) (wm : r.m = "WM") (act : ActualStep s t n l ms)
    (key : n.node.key = "复原") : flagged t = false ∧ gauge t.now = gauge s.now := by
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 prev
  have shape := List.all_eq_true.mp reset_shape _ tr.mem
  simp only [resets,key,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at shape
  have empty := Rule.Event.Evidence.cleared act.ran shape.1.1
  obtain ⟨_,_,read,put⟩ := pre_lookup act.ran (containsWrite_mem shape.1.2) (by simpa using shape.2)
  have seen : Reads s (Rule.Source.view (snapshot s)) := by
    apply get_start dec init prev wm
    intro k m
    obtain ⟨_,can⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp visible k m)
    exact visible_lookup can _
  have link : Linked program.library "G5.复槽" "_单位" (.cond (moduleIs "WM") (f "meter") initialMeter) :=
    ⟨_,_,rfl,rfl,rfl⟩
  rw [Rule.Source.actual_view tr.mem,unit_call link,Death.eval_cond (seen.test _ _ _),
    if_pos (by decide),field_now seen.amount] at read
  cases read
  exact ⟨by simp [flagged,empty],by rw [gauge,put]⟩

def higher (b : Read) := b.prior.meter < b.post.meter

theorem parse_step (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (safe : Intact root) (seat : a ∈ who)
    (act : ActualStep s t n l ms) :
    (∃ b ∈ slice s a ms, higher b) ↔ gauge s.now < gauge t.now := by
  have hop : Hop a s t (slice s a ms) := ⟨n,l,ms,act.norm,act.lab,act.ran,act.sent,rfl⟩
  have left := Supplies.reachable init prev seat safe
  have right := Supplies.reachable init (.extend prev act.edge) seat safe
  rw [←left.meter,←right.meter]
  constructor
  · rintro ⟨b,mem,hit⟩
    have panel : b.kind = "盘面" := by
      by_cases tag : b.kind = "盘面"
      · exact tag
      have no : b.msg.1 ≠ "盘面" := tag
      rw [higher,hop.read mem,Panel.step,if_neg (by simpa using no)] at hit
      exact False.elim ((Nat.lt_irrefl _) hit)
    have seen := (hop.panel init prev safe mem panel).2
    rw [higher,seen.before,seen.after] at hit
    exact hit
  · intro hit
    have diff : Received s a ≠ Received t a := by
      intro eq
      rw [eq] at hit
      exact Nat.lt_irrefl _ hit
    obtain ⟨b,mem,panel⟩ := EventFailure.panel_required hop diff
    have seen := (hop.panel init prev safe mem panel).2
    exact ⟨b,mem,by rw [higher,seen.before,seen.after];exact hit⟩

theorem early (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (reach : Reach program root t) (auth : a ∈ who)
    (pc : t.pc = pcAt k) (early : k ∈ startKeys)
    (mem : b ∈ records {} 0 (Joint.visible t a)) (kind : higher b) :
    b.prior.cycle < loopN t := by
  induction reach generalizing k with
  | initial => simp [Joint.visible,(Finale.initial_control init).1,records] at mem
  | @extend s t l prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨env,g,out,e⟩ := act.transit init prev
    have checked := List.all_eq_true.mp (List.all_eq_true.mp key_routes _ e.mem) (g,out) e.entry
    rw [e.jump pc] at checked
    have before := (Bool.and_eq_true_iff.mp checked).1
    simp only [List.contains_iff_mem.mpr early,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,beq_iff_eq,List.contains_iff_mem] at before
    rw [act.rows] at mem
    have past := (List.mem_append.mp mem).resolve_right (by
      intro fresh
      have flat := List.all_eq_true.mp (List.all_eq_true.mp flat_on_entry _ e.mem) (g,out) e.entry
      rw [e.jump pc,fixed_on,List.contains_iff_mem.mpr (List.mem_append_left _ early),
        Bool.not_true,Bool.false_or] at flat
      have diff := (parse_step init prev safe auth act).mp ⟨_,fresh,kind⟩
      rw [gauge,gauge,e.unchanged flat] at diff;exact Nat.lt_irrefl _ diff)
    have advance := e.loop_advance (Invariant.reachable_layout init prev).1
    rcases before.2 with old|⟨split,route⟩
    · exact Nat.lt_of_lt_of_le (ih e.pc old past) advance.1
    have jump : t.pc = pcAt "商议" ∨ t.pc = pcAt "手下初区" := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at route
      rcases route with rfl|rfl <;> simp [pc]
    exact Nat.lt_of_le_of_lt (cycle_seen init safe prev auth past)
      (advance.2.2 (e.pc.trans (congrArg pcAt split)) jump)

end Rising

end Joint.ModuleSupport.Delta
