import Protagonist.ModuleIncidentPrefix

/-! 原出口使用旧态上的 predicted。把其当事人求值和版图求值分别还原到同一公告前置写入。 -/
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

theorem on_board {actor : String} (h : (Source.view mid).now.lookup "actorZone" =
    some (.key "区域" actor)) (lib : Library) (env : Row) :
    eval lib (Source.view mid) env (boards.has Event.actorZone) =
        .ok (.b (boardNames.contains actor)) := by
  have boards : eval lib (Source.view mid) env Deal.boards =
      .ok (.many .seq areaT (boardNames.map (V.key "区域"))) := by rw [Deal.boards,eval.eq_1];rfl
  rw [E.has,Event.actorZone,Death.eval_at_bin _ boards (field_now h)]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem equivalence {b : Bool} {choice : E}
    (dec : Decoded z g cap i d)
    (h : Announcement d root u a e s u n l ms env mid raw old post wire)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (write : Rule.Agree.containsWrite n.node.effect.pre "eventActors" (.call Event.getActors.key choice) = true)
    (guard : eval program.library (Source.view (snapshot s)) env (Event.predicted choice) = .ok (.b b)) :
    e.announced = b := by
  obtain ⟨result,val,saved⟩ := h.step.pre_read write
  have saved' : (Source.view mid).now.lookup "eventActors" = some result :=
    (visible_lookup (t:=seqT cardT) (by rfl) _).trans saved
  obtain ⟨zone,read,held⟩ := h.inputs.2.2
  have act := h.actual
  rcases or_cond guard with ⟨yes,top⟩|⟨away,people⟩
  · rw [E.b,eval.eq_1] at top;cases top
    have grouped := (h.item line).1
    have crowd : (Item.mk key actor).crowd = true := by
      rcases or_cond yes with ⟨known,_⟩|⟨_,bad⟩
      · rw [grouped.collective] at known; exact V.b.inj (Except.ok.inj known)
      rw [E.b,eval.eq_1] at bad;cases bad
    have name := (actor_domain dec line).2
    rw [if_pos crowd] at name
    rw [Death.eval_cond yes,if_pos rfl,grouped.zone name] at read
    cases read
    rcases or_cond act with ⟨_,direct⟩ | ⟨_,proof⟩
    · rw [E.b,eval.eq_1] at direct;exact (V.b.inj (Except.ok.inj direct)).symm
    have area := on_board held program.library env
    rw [List.contains_iff_mem.mpr name] at area
    rw [area] at proof;exact (V.b.inj (Except.ok.inj proof)).symm
  rw [Death.eval_cond away,if_neg (by decide),Event.nowhere,area,E.key,eval.eq_1] at read;cases read
  have same : eval program.library (Source.view mid) env (no (empty Event.actors)) = .ok (.b b) := by
    rw [no,empty,E.eq,eval.eq_4,eval.eq_5,E.size,eval.eq_4,val,E.n,eval.eq_1] at people
    rw [no,empty,E.eq,eval.eq_4,eval.eq_5,E.size,eval.eq_4,Event.actors,field_now saved',E.n,eval.eq_1]
    exact people
  rw [Event.passed,either,Death.eval_cond same] at act
  cases b
  · rw [if_neg (by decide),on_board held,show boardNames.contains "候场" = false by decide] at act
    exact (V.b.inj (Except.ok.inj act)).symm
  rw [if_pos rfl,E.b,eval.eq_1] at act
  exact (V.b.inj (Except.ok.inj act)).symm

def accepted (node : Node) (gate choice : E) :=
  Rule.Agree.containsWrite node.effect.pre "eventActors" (.call Event.getActors.key choice) &&
  (sameE gate (both (Event.predicted choice) Event.areaSelectable) ||
    sameE gate (both (Event.predicted choice) (no Event.areaSelectable)))

def direct (node : Node) (gate : E) : Rule.Space.Cost.Target → Bool
  | .jump k => node.point != 301 || closedKeys.contains k ||
      accepted node gate Event.detectiveOrigin || accepted node gate Flow.x
  | _ => true

theorem initial : program.nodes.all fun n =>
    n.effect.exits.all fun e => direct n e.1 (target e.2) := by decide +kernel

theorem collected {choice : E} {guard : E} {out : Exit} {vals : Row}
    (dec : Decoded z g cap i d)
    (h : Announcement d root u a e s u n l ms env mid raw old post wire)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (tr : Transit s u l n vals guard out)
    (read : accepted n.node guard choice = true) : e.announced = true := by
  obtain ⟨written,leg⟩ := Bool.and_eq_true_iff.mp read
  have run := tr.guard
  obtain ⟨_,bound,same⟩ := h.step.values
  cases Except.ok.inj (bound.symm.trans tr.bound)
  rw [← same,Progress.view,Source.actual_view tr.mem] at run
  refine equivalence dec h line written ?_
  rcases Bool.or_eq_true_iff.mp leg with a|a <;> rw [sameE_eq a] at run
  all_goals
    rcases or_cond run with ⟨yes,_⟩|⟨_,bad⟩
    · exact yes
    rw [E.b,eval.eq_1] at bad;cases bad

theorem From301.happened {k} (f : From301 d root a e x)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (pc : x.pc = pcAt k) (sel : InStages k) : e.announced = true := by
  have result := f.before_core (P:=fun s => ∀ k, s.pc = pcAt k → InStages k → e.announced = true)
    init dec pc sel
  apply result _ _ k pc sel
  · intro s u n l ms env mid raw old post wire head k position good
    have act : ActualStep s u n l ms := ⟨head.norm,head.legal,head.edge,head.sent⟩
    obtain ⟨_,gate,out,tr⟩ := act.transit init.1 head.pre
    have entered := List.all_eq_true.mp (List.all_eq_true.mp initial _ tr.mem) (gate,out) tr.entry
    rw [tr.jump position,direct,head.point,bne_self_eq_false,Bool.false_or,
      show closedKeys.contains k = false by simp [good.2],Bool.false_or] at entered
    rcases Bool.or_eq_true_iff.mp entered with x|x <;> exact collected dec head line tr x
  intro s u n l ms _ reach act _ early _ prev k position good
  exact prev n.node.key (pc_key init.1 reach act.norm) early

theorem From301.announced {k} (f : From301 d root a e x)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (pc : x.pc = pcAt k) (sel : k ∈ Track.selections) : e.announced = true := by
  have checked : Track.selections.all (fun k => seventh.contains k && !closedKeys.contains k) :=
    by decide +kernel
  exact f.happened init dec line pc (by simpa [InStages] using List.all_eq_true.mp checked k sel)

end Joint.ModuleSupport.Origin.Incident
