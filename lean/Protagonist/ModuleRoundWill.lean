import Protagonist.ModuleRoundBulletin

/-! 还原发生的遗言。核对隐藏键、公开题和实到人数，不以同标题伪造事件作证。 -/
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

variable {title key actor note : String}
def Will (k : String) := k = "AHR.E10" ∨ k = "LL.E10"

theorem scheduled_will (mem : key ∈ Make.events z.m title) (yes : Will key) :
    (z.m = "AHR" ∨ z.m = "LL") ∧ title = "遗言" := by
  unfold Make.events at mem
  rw [incident_contents] at mem
  obtain ⟨v,inside,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨r,k,label⟩,m,rfl⟩ := List.mem_map.mp inside
  simp only [incidentRow] at hit
  split at hit
  · rename_i ok
    cases hit
    have table : incidentRows.all fun v => (v.2.1 != "AHR.E10" && v.2.1 != "LL.E10") ||
        ((v.1 == "AHR" || v.1 == "LL") && v.2.2 == "遗言") := by decide +kernel
    have relevant := List.all_eq_true.mp table _ m
    simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at relevant
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases yes with h|h <;> subst key <;> simp [ok.1] at relevant
    all_goals exact ⟨relevant.1,(ok.2.resolve_right (by decide)).trans relevant.2⟩
  · contradiction

theorem commanded (mode : z.m = "AHR" ∨ z.m = "LL")
    (keyed : key ∈ Make.events z.m "遗言") : Will key := by
  rcases mode with h|h <;> rw [h] at keyed
  · exact .inl (List.mem_singleton.mp keyed)
  · exact .inr (List.mem_singleton.mp keyed)

theorem will_inputs (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (h : FromStep s n l ms env mid raw old post wire) (point : n.node.point = 301)
    (num : Nat) (day : s.now.lookup "day" = some (.n num))
    (line : d.ordered.lookup num = some (title,note,key,actor))
    (prev : Reach program root s) :
    EventAt (Rule.Source.view (snapshot s)) ⟨key,actor⟩ ∧ EventAt (Rule.Source.view mid) ⟨key,actor⟩ := by
  have dg : grant program.schema 310 .now "day" = some .nat := by rfl
  have cg : grant program.schema 310 .now "calendar" = some (seqT dayT) := by rfl
  obtain ⟨_,_,put⟩ := h.before
  have fixed : allow program.schema n.node.point "calendar" = none :=
    Invariant.no_config_write _ _ _ (by decide) _
  have cal := held_calendar init dec prev
  have entire (snap : Snapshot) (same : snap.now.lookup "day" = s.now.lookup "day")
      (fixed : snap.now.lookup "calendar" = s.now.lookup "calendar") :
      EventAt (Rule.Source.view snap) ⟨key,actor⟩ := by
    constructor <;> intro lib ctx
    all_goals
      have value : eval lib (Rule.Source.view snap) ctx Event.today = _ := exact_today ((visible_lookup dg snap.now).trans (same.trans day))
        ((visible_lookup cg snap.now).trans (fixed.trans cal)) line lib ctx
      change eval lib (Rule.Source.view snap) ctx Event.today = _ at value
      simp only [Event.actual,Event.named,dayEvent,dayActor,E.first,E.second,eval.eq_4,value]
      rfl
  exact ⟨entire (snapshot s) rfl rfl,entire mid (h.frame (at_301 h.node point).1)
    ((install_frame put).2.2 _ (.inr fixed))⟩

theorem will_people (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (h : FromStep s n l ms env mid raw old post wire) (point : n.node.point = 301)
    {num : Nat} (line : d.ordered.lookup num = some (title,note,key,actor))
    (before : EventAt (Rule.Source.view (snapshot s)) ⟨key,actor⟩) (will : Will key) :
    ∃ xs, (Rule.Source.view mid).now.lookup "eventActors" = some (.many .seq cardT xs) ∧
      (Rule.Source.view mid).now.lookup "actorZone" = some (.key "区域" "候场") := by
  have single : (Item.mk key actor).crowd = false := by rcases will with eq|eq <;> rw [eq] <;> rfl
  have info := List.all_eq_true.mp real_inputs _ h.node
  simp only [actualInputs,point,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq] at info
  obtain ⟨_,test,hz⟩ := h.pre_read info.2
  rw [zone_at before single test] at hz
  have seen : (Rule.Source.view mid).now.lookup "eventActors" = mid.now.lookup "eventActors" :=
    visible_lookup (by rfl) _
  have place : (Rule.Source.view mid).now.lookup "actorZone" = mid.now.lookup "actorZone" :=
    visible_lookup (by rfl) _
  rw [seen,place]
  rcases info.1.2 with pick|pick
  all_goals
    obtain ⟨_,first,held⟩ := h.pre_read pick
    obtain ⟨xs,rfl,_⟩ := stored_names dec init line single before first
    exact ⟨xs,held,hz⟩


theorem will_tracks (h : FromStep s n l ms env mid raw old post wire)
    (point : n.node.point = 301) (ran : execute program s n l = .ok u) :
    ∃ out, eval program.library (Rule.Source.view mid) env
      (Event.repeatFor Event.directPlan) = .ok out ∧ u.now.lookup "eventTracks" = some out := by
  have all : program.nodes.all (fun v => v.point != 301 ||
    Rule.Agree.containsWrite v.effect.patch "eventTracks" (Event.repeatFor Event.directPlan)) = true :=
    by decide +kernel
  have found := List.all_eq_true.mp all _ h.node
  simp only [point,bne_self_eq_false,Bool.false_or] at found
  obtain ⟨_,writes,put⟩ := h.after
  obtain ⟨_,read,data⟩ := written_eval writes (Rule.Agree.containsWrite_mem found)
  rw [Rule.Source.actual_view h.node] at read
  rw [h.recorded ran]
  exact ⟨_,read,install_present put data⟩

theorem event_301 (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (other : q.header.m ≠ "FS") (seat : v.seat ∈ who)
    (prev : Reach program root s) (act : ActualStep s u n l ms) (rest : Reach program u t)
    (point : n.node.point = 301) (live : ¬ Track.Stored NoWill u.now) :
    Reason (observed t q v) z (loopN s + 1) := by
  obtain ⟨ctx,_,_,_,_,_,step⟩ := from_step init.1 prev act.norm act.lab act.sent
  obtain ⟨num,title,day,⟨note,key,actor,line⟩,name⟩ := step.public_title init dec prev act.norm point
  obtain ⟨first,last⟩ := will_inputs dec init step point num day line prev
  obtain ⟨out,run,read⟩ := will_tracks step point act.ran
  have applied : Will key := by
    by_cases keyA : key = "AHR.E10"
    · exact .inl keyA
    by_cases keyL : key = "LL.E10"
    · exact .inr keyL
    exact False.elim (live ⟨_,read,repeated (P := NoWill) ⟨by decide,by decide⟩ ⟨keyA,keyL⟩
      (last.actual _ _) run⟩)
  let desc : Section := ⟨⟨0,{day := num},("",[title]),{}⟩,[],none⟩
  obtain ⟨model,code⟩ := scheduled_will (actor_domain (e := desc) dec line).1 applied
  obtain ⟨xs,actors,zone⟩ := will_people dec init step point line first applied
  obtain ⟨ys,ty,eq,size⟩ := by_number actors zone run
  have more : xs.isEmpty = false := by
    cases xs with
    | nil =>
      have nil : ys = [] := List.length_eq_zero_iff.mp size
      have stored := repeated (P := fun _ => True) trivial trivial (last.actual _ _) run
      obtain ⟨_,shape,all⟩ := stored
      rw [eq,nil] at shape
      cases shape
      exact False.elim (live ⟨_,read,_,eq,fun _ mem => by rw [nil] at mem; contradiction⟩)
    | cons => rfl
  have actual := passed_exact actors zone program.library ctx
  rw [more,Bool.not_false,Bool.true_or] at actual
  rw [Rule.Source.actual_view step.node] at name
  obtain ⟨r,inside,msg⟩ := delivered_301 step point seat name actual
  have tag : r.kind = "事件" := congrArg Prod.fst msg
  have original := step.event_prior init.1 prev inside tag
  have full := follow (.extend prev act.edge) rest
  have sent := (active_reads (Finale.initial_control init.1).1 full v.seat r).mpr
    ⟨_,_,_,_,_,prev,act.norm,act.lab,act.ran,act.sent,inside,rest⟩
  obtain ⟨pre,tail,rows⟩ := List.append_of_mem sent
  let sect := Section.mk r (restBody tail) (nextChange tail)
  have event : sect ∈ (observed t q v).events := by
    simp only [observed,extract,other,beq_eq_false_iff_ne.mpr other,Bool.false_eq_true,if_false]
    exact (sections_iff _ _ _).mpr ⟨_,_,_,rows,beq_iff_eq.mpr tag,rfl⟩
  have loop : r.prior.cycle = loopN s := by
    have read := (received_time init.1 (Finale.initial_control init.1).1 prev seat
       (intact_origin dec init)).1
    rw [original,loopN,Invariant.nat,read]
  change title = "遗言" at code; left
  refine Bool.and_eq_true_iff.mpr ⟨by simpa only [Bool.or_eq_true,beq_iff_eq] using model,?_⟩
  exact List.any_eq_true.mpr ⟨sect,event,by simp [sect,loop,Section.code,Section.announced,msg,code]⟩

end Joint.ModuleSupport.Delta.StartRound
