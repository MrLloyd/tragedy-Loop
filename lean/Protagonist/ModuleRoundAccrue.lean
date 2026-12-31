import Protagonist.ModuleRoundForced

/-! 遗言从真实公告进入首段、经过可选的虚位、实际提交并进入待授牌。
    归纳状态采用将消费本次效果的轮号。 -/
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
variable {title key actor note : String} {out : V}


variable {k : String} {guard : E} {dest : Machine.Exit} {ctx : Row}

def rejected (node : Node) (gate choice : E) :=
  sameE gate (no (Event.predicted choice)) &&
  Rule.Agree.containsWrite node.effect.pre "eventActors" (.call Event.getActors.key choice)

def leftOpen (node : Node) (gate : E) : Rule.Space.Cost.Target → Bool
  | .jump k => node.point != 301 || ["七虚位","七段"].contains k ||
      rejected node gate Event.detectiveOrigin || rejected node gate Flow.x
  | _ => true

theorem opening_paths : program.nodes.all fun n => n.effect.exits.all fun q =>
    leftOpen n q.1 (target q.2) := by decide +kernel

theorem begins (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (leg : Transit s u l n ctx guard dest) (pc : u.pc = pcAt k)
    (mode : z.m = "AHR" ∨ z.m = "LL") (title : e.code = "遗言")
    (yes : e.announced = true)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    k ∈ ["七虚位","七段"] := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp opening_paths _ leg.mem) (guard,dest) leg.entry
  rw [leg.jump pc,leftOpen,h.point,bne_self_eq_false,Bool.false_or] at check
  by_cases skip : k ∈ ["七虚位","七段"]; exact skip
  rw [show ["七虚位","七段"].contains k = false by simp [skip],Bool.false_or] at check
  obtain ⟨entered,_⟩ := actor_domain dec line
  rw [title] at entered
  obtain ⟨xs,held,zone⟩ := will_people dec init h.step h.point line (h.item line).1 (commanded mode entered)
  have actors : mid.now.lookup "eventActors" = some (.many .seq cardT xs) :=
    (visible_lookup (show grant program.schema 310 .now "eventActors" = some (seqT cardT) by rfl) _).symm.trans held
  have fail (choice : E) (test : rejected n.node guard choice = true) : False := by
    obtain ⟨gate,written⟩ := Bool.and_eq_true_iff.mp test
    have off := leg.guard
    obtain ⟨_,bound,same⟩ := h.step.values
    cases Except.ok.inj (bound.symm.trans leg.bound)
    rw [← same,sameE_eq gate,Progress.view,Rule.Source.actual_view leg.mem] at off
    have refused := flip_exact (b := Event.predicted choice) (.inl rfl) off
    rcases or_cond refused with ⟨_,unexpected⟩|⟨_,emptyList⟩
    · rw [E.b,eval.eq_1] at unexpected;cases unexpected
    have vanished := flip_exact (b := empty (.call Event.getActors.key choice)) (.inl rfl) emptyList
    obtain ⟨_,_,null⟩ := Finale.Answers.empty_run vanished
    obtain ⟨_,value,write⟩ := h.step.pre_read written
    rw [null] at value
    cases value
    rw [write] at actors
    cases actors
    have flag := h.actual
    rw [passed_exact held zone,yes] at flag
    cases flag
  exact False.elim ((Bool.or_eq_true_iff.mp check).elim (fail _) (fail _))

def Effect (s : State) (k : String) :=
  s.now.lookup "dueGrant" = some (.b true) ∨
    k ∈ ["七虚位","七段"] ∧ Primed false s.now ∨ k = "七提交" ∧ Prepared false s.now


theorem on_path : program.nodes.all fun n =>
    (n.key != "七虚位" || (stableField n "eventTracks" &&
       n.effect.exits.all fun q => match target q.2 with | .jump k => k == "七段" | _ => true)) &&
    (n.key != "七提交" || earns n) := by decide +kernel

theorem advance (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (act : ActualStep s t n l ms)
    (leg : Transit s t l n env guard dest) (pc : t.pc = pcAt k)
    (field : stableField n.node "dueGrant" = true ∨ earns n.node = true)
    (before : Effect s n.node.key) : Effect t k := by
  have shape := Bool.and_eq_true_iff.mp (List.all_eq_true.mp on_path _ leg.mem)
  rcases before with active|⟨pending,ready⟩|⟨last,applied⟩
  · left
    rcases field with stable|commit
    · rwa [leg.unchanged stable]
    obtain ⟨_,_,bit,write,_⟩ := earned_at init prev leg commit
    rw [active] at bit
    cases bit;exact write
  · rcases List.mem_cons.mp pending with virtual|main
    · have holding := shape.1
      rw [virtual,bne_self_eq_false,Bool.false_or] at holding
      obtain ⟨unchanged,flow⟩ := Bool.and_eq_true_iff.mp holding
      have arc := List.all_eq_true.mp flow (guard,dest) leg.entry
      rw [leg.jump pc] at arc
      obtain ⟨xs,saved,valid⟩ := ready
      refine .inr (.inl ⟨by rw [show k = "七段" from beq_iff_eq.mp arc];decide,
        xs,(leg.unchanged unchanged).trans saved,valid⟩)
    · exact .inr (.inr (selected_fixed init prev act leg (List.mem_singleton.mp main) ready pc))
  · have commit := shape.2
    rw [last,bne_self_eq_false,Bool.false_or] at commit
    obtain ⟨_,_,_,write,flag⟩ := earned_at init prev leg commit
    have live : (Invariant.items s.now "eventBatch").isEmpty = false := by simp [applied.2]
    left
    simpa only [flag true applied.1,live,Bool.not_false,Bool.true_and,Bool.or_true] using write


theorem gets_paid (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (kind : e.start.kind = "事件") (mode : z.m = "AHR" ∨ z.m = "LL")
    (title : e.code = "遗言") (yes : e.announced = true) (clean : "黑猫" ∉ g.names)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (prev : Reach program root t) (pc : t.pc = pcAt k) (live : k ∉ finalKeys)
    (member : e.start ∈ records {} 0 (visible t a)) :
    e.start.prior.cycle + 1 ≤ register t k ∧
      (e.start.prior.cycle + 1 = register t k → Effect t k) := by
  induction prev generalizing k with
  | initial => simp [visible,(Finale.initial_control init.1).1,records] at member
  | @extend s t l prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨_,guard,dest,leg⟩ := act.transit init.1 prev
    obtain ⟨keep,transition⟩ := transfer init.1 prev leg pc live
    rw [act.rows] at member
    rcases List.mem_append.mp member with before|fresh
    · obtain ⟨limit,due⟩ := ih leg.pc keep before
      rcases transition with ⟨reset,_⟩|⟨time,stable⟩
      · have paths : program.nodes.all fun n => n.key != "复原" ||
            (stableField n "loop" && n.effect.exits.all fun q => match target q.2 with
            | .jump k => !startKeys.contains k | _ => true) := by decide +kernel
        have ok := List.all_eq_true.mp paths _ leg.mem
        rw [reset,bne_self_eq_false,Bool.false_or] at ok
        obtain ⟨field,ready⟩ := Bool.and_eq_true_iff.mp ok
        have stepOk := List.all_eq_true.mp ready (guard,dest) leg.entry
        rw [leg.jump pc] at stepOk
        have late : k ∉ startKeys := by simpa using stepOk
        have same : loopN t = loopN s := by simp only [loopN,Invariant.nat,leg.unchanged field]
        rw [reset,register,if_pos (by decide : "复原" ∈ startKeys)] at limit
        rw [register,if_neg late,same]
        exact ⟨Nat.le.step limit,fun h => False.elim (by omega)⟩
      · rw [←time]
        exact ⟨limit,fun h => advance init.1 prev act leg pc stable (due h)⟩
    · obtain ⟨pre,tail,eq⟩ := List.append_of_mem fresh
      have hop : Hop a s t (pre ++ e.start :: tail) :=
        ⟨n,l,ms,act.norm,act.lab,act.ran,act.sent,eq.symm⟩
      obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := hop_301 init dec prev hop kind
      have act' : ActualStep s t _ _ _ := ⟨h.norm,h.legal,h.edge,h.sent⟩
      obtain ⟨_,_,_,used⟩ := act'.transit init.1 prev
      have freshPath := begins dec init h used pc mode title yes line
      have outsider : k ∉ startKeys := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at freshPath
        rcases freshPath with rfl|rfl <;> decide
      have time := (received_time init.1 (Finale.initial_control init.1).1 prev h.seat
        (intact_origin dec init)).1
      have old : e.start.prior.cycle = loopN s := by rw [h.prior,loopN,Invariant.nat,time]
      refine ⟨?_,fun _ => .inr (.inl ⟨freshPath,first_ready dec init h mode title yes clean line⟩)⟩
      rw [register,if_neg outsider,old]
      exact Nat.add_le_add_right (leg.loop_advance (Invariant.reachable_layout init.1 prev).1).1 1

end Joint.ModuleSupport.Delta.StartRound
