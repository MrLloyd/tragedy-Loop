import Protagonist.ModuleIncidentWords

/-! 从真实 317 回查 316 的 MC 守卫。MZ 伪造事件不会受愚者结算影响。 -/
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

open Rule.Source Rule.Agree

def approachesFool (gate : E) : Rule.Space.Cost.Target → Bool
  | .jump name => name != "七愚者" || sameE gate Event.fool
  | _ => true

theorem fool_graph : program.nodes.all fun n =>
    (n.point != 317 || n.key == "七愚者") &&
      n.effect.exits.all (fun x => approachesFool x.1 (target x.2)) := by decide +kernel

theorem at_fool (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (pre : Reach program root s) (pc : s.pc = pcAt "七愚者") : z.m = "MC" := by
  cases pre with
  | initial =>
    have bad := same_pc ((Finale.initial_control init.1).2.symm.trans pc)
    contradiction
  | @extend s t l prev edge =>
    obtain ⟨_,_,_,_,tr⟩ := transit Invariant.installed_verify init.1 prev edge
    have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fool_graph _ tr.mem)).2
    have tested := List.all_eq_true.mp ok _ tr.entry
    rw [tr.jump pc,approachesFool,bne_self_eq_false,Bool.false_or] at tested
    dsimp only at tested
    have run := tr.guard
    rw [Progress.view,Source.actual_view tr.mem,sameE_eq tested] at run
    obtain ⟨_,left,right⟩ := equal_values (checked_both run).1
    have mode : (Source.view (snapshot s)).now.lookup "m" = some (.key "模组" z.m) :=
      (visible_lookup (by rfl) _).trans (configured dec init prev (by decide))
    rw [field_now mode] at left
    rw [E.key,eval.eq_1] at right
    exact (V.key.inj (Except.ok.inj (left.trans right.symm))).2

theorem fake_counters (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (k : Keyed d e "MZ.E3") (other : z.m ≠ "MC") (inside : r ∈ e.body) :
    r.post.counters = r.prior.counters := by
  by_cases kind : r.kind = "盘面"
  · obtain ⟨s,u,n,l,ms,pre,act,pos,_,seat,f⟩ := rewind init dec reach mem inside
    have safe := intact_origin dec init
    have seen := seen_panel init.1 pre act.norm act.lab act.ran act.sent seat safe pos kind
    apply (stock_series init.1 pre act pos kind seen).1
    by_cases pt : n.node.point = 311
    · obtain ⟨_,_,_,_,_,_,before,frame⟩ := f.before311 init dec act pt
      exact ((simple_state before init dec frame k).after init.1 pre act pt).1
    rcases (Track.except_batch init.1 pre act (f.point init.1 safe act) pt).2 with
      held|⟨point,_⟩
    · exact same_stock init.1 pre held
    rcases point with yes|yes
    · exact False.elim (not_triggered dec init k f act (.inl yes))
    obtain ⟨_,_,_,tr⟩ := act.transit init.1 pre
    have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fool_graph _ tr.mem)).1
    rw [yes,bne_self_eq_false,Bool.false_or,beq_iff_eq] at test
    exact False.elim (other (at_fool dec init pre (by rw [tr.pc,test])))
  exact congrArg Panel.counters ((Track.read_shape init dec reach mem inside).2 kind)

theorem fake_mode (dec : Decoded z g cap i d)
    (line : d.ordered.lookup e.date = some (e.code,note,"MZ.E3",actor)) : z.m ≠ "MC" := by
  intro eq
  have member := (actor_domain dec line).1
  rw [eq] at member
  have valid := event_title (actor:="") member
  obtain ⟨⟨m,k,t⟩,yes,eq⟩ := List.mem_map.mp valid
  have other : ∀ x ∈ directory "MC", x.2.1 ≠ "MZ.E3" := by decide +kernel
  exact other _ yes (V.key.inj (Prod.mk.inj eq).1).2

end Joint.ModuleSupport.Origin.Incident
