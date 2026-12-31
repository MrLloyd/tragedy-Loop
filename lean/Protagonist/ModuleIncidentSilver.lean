import Protagonist.ModuleIncidentFixed
import Protagonist.ModuleRoundAccrue
import Protagonist.ModuleLetterRaised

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

/-! 直接发生的银色子弹。只要当事者非黑猫，至少一个原始分量的第 9 列为真。
    第 0 段与遗言共用同一有序积及选参定理。 -/

theorem silver_head (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (h : Announcement d root u a e s u n l ms env mid raw old post wire)
    (line : d.ordered.lookup e.date = some (e.code,note,"MC.E11",actor))
    (yes : e.announced = true) (notCat : actor ≠ "黑猫") :
    Primed true u.now := by
  have f : From301 d root a e u := ⟨_,_,_,_,_,_,_,_,_,_,_,[],h,.nil,by simp [Unchanged]⟩
  have one : (Item.mk "MC.E11" actor).crowd = false := rfl
  obtain ⟨xs,_,_,width,_,real⟩ := f.people init dec line one
  have now := (h.item line).2
  have noCat : eval program.library (Rule.Source.view mid) env Event.cat = .ok (.b false) := by
    rw [Event.cat,cmp (now.card (actor_names dec init line one).1 _ _)
      (show eval program.library (Rule.Source.view mid) env (Casting.card "黑猫") =
        .ok (.key "卡" "黑猫") by rw [Casting.card,E.key,eval.eq_1];rfl)]
    simp [notCat]
  obtain ⟨_,run,read⟩ := tracks h
  obtain ⟨ys,rfl,origins⟩ := every_track (silver:=true) (key:="MC.E11") rfl (now.actual _ _) noCat run
  refine ⟨ys,read,?_,origins⟩
  intro nil
  rw [Track.Width,Invariant.items,read,nil] at width
  exact real.mp yes (List.length_eq_zero_iff.mp width.symm)

theorem silver_begins (dec : Decoded z g cap i d)
    (h : Announcement d root u a e s u n l ms env mid raw old post wire)
    (line : d.ordered.lookup e.date = some (e.code,note,"MC.E11",actor))
    (yes : e.announced = true) (leg : Transit s u l n ctx guard dest) (pc : u.pc = pcAt k) :
    k ∈ ["七虚位","七段"] := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp opening_paths _ leg.mem) (guard,dest) leg.entry
  rw [leg.jump pc,leftOpen,h.point,bne_self_eq_false,Bool.false_or] at check
  by_cases skip : k ∈ ["七虚位","七段"]; exact skip
  rw [show ["七虚位","七段"].contains k = false by simp [skip],Bool.false_or] at check
  have fail (choice : E) (test : rejected n.node guard choice = true) : False := by
    obtain ⟨gate,written⟩ := Bool.and_eq_true_iff.mp test
    have off := leg.guard
    obtain ⟨_,bound,same⟩ := h.step.values
    cases Except.ok.inj (bound.symm.trans leg.bound)
    rw [← same,sameE_eq gate,Progress.view,Rule.Source.actual_view leg.mem] at off
    have refused := flip_exact (b := Event.predicted choice) (.inl rfl) off
    have no := equivalence dec h line written refused
    rw [yes] at no; contradiction
  exact False.elim ((Bool.or_eq_true_iff.mp check).elim (fail _) (fail _))

def silverCommit (n : Node) := Rule.Source.has n "eventEnd" (either (f "eventEnd") (Event.any 9)) &&
  Rule.Source.prior n "eventEnd" && Rule.Source.prior n "eventBatch"

theorem silver_write (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (leg : Transit s t l n env guard dest)
    (commit : silverCommit n.node = true)
    (yes : s.now.lookup "eventEnd" = some (.b true) ∨ Prepared true s.now) :
    t.now.lookup "eventEnd" = some (.b true) := by
  simp only [silverCommit,Bool.and_eq_true] at commit
  have full := (Invariant.reachable_layout init prev).1
  obtain ⟨mid,_,val,data,read,post⟩ :=
    Rule.Source.committed full leg.mem leg.run leg.bound commit.1.1
  obtain ⟨_,old,ty⟩ := full.1 "eventEnd" _ rfl
  obtain ⟨earlier,rfl⟩ := typed_bit ty
  change s.now.lookup _ = _ at old
  have flag : (Rule.Source.view mid).now.lookup "eventEnd" = some (.b earlier) :=
    (visible_lookup (show grant program.schema 310 .now "eventEnd" = some .bit by decide +kernel) _).trans
      ((data.priorField _ commit.1.2).trans old)
  rw [either,Rule.Death.eval_cond (field_now flag)] at read
  cases earlier
  · have ready := yes.resolve_left (by rw [old];simp)
    obtain ⟨_,look,typed⟩ := full.1 "eventBatch" _ rfl
    obtain ⟨xs,rfl,types⟩ := typed_many typed
    have seen : (Rule.Source.view mid).now.lookup "eventBatch" = some (.many .seq Event.impactT xs) :=
      (visible_lookup (show grant program.schema 310 .now "eventBatch" = some (seqT Event.impactT)
        by decide +kernel) _).trans ((data.priorField _ commit.2).trans look)
    obtain ⟨⟨_,hit,marker⟩,ne⟩ := ready
    cases Option.some.inj (look.symm.trans hit)
    rw [Invariant.items,hit] at ne
    change xs ≠ [] at ne
    have on : eval program.library (Rule.Source.view mid) (env ++ n.env) (Event.any 9) = .ok (.b true) := by
      have test : xs.any (fun _ => true) = true := by cases xs <;> first | contradiction | rfl
      rw [← test];apply Origin.any_of (by decide) (field_now seen)
      intro x m
      have bit : Track.Column x 9 (.b true) := marker x ⟨_,_,_,rfl,m⟩
      exact bit (by rw [Casting.v,eval.eq_2];rfl)
    rw [if_neg (by decide),on] at read
    cases read; exact post
  · rw [if_pos rfl,E.b,eval.eq_1] at read
    cases read;exact post

end Joint.ModuleSupport.Origin.Incident
