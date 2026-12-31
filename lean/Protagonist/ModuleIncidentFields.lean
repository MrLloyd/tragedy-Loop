import Protagonist.ModuleIncidentTrack
import Protagonist.ModuleEventPaired

/-! 同一 301 的正式真键、当事者和冻结轨。沿 310 的真正队列更新保存轨数、域及先后次序。 -/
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


theorem on_occurrence (h : Announcement d root t a e s u n l ms env mid raw old post wire) :
    n.node.effect.patch = Event.onOccurrence := by
  have nodes : n.node ∈ atKey program "七事件" := List.mem_filter.mpr ⟨h.step.node,
    beq_iff_eq.mpr h.inputs.1⟩
  rw [entry_rows] at nodes
  have pt := h.point
  simp only [List.mem_cons,List.not_mem_nil,or_false] at nodes
  rcases nodes with eq|eq|eq
  · rw [eq] at pt;contradiction
  all_goals rw [eq];rfl

theorem shared (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (k : String) (given : k ∈ ["eventActors","actorZone"]) :
    u.now.lookup k = (Source.view mid).now.lookup k := by
  rw [h.step.recorded h.edge]
  change post.now.lookup k = _
  obtain ⟨w,prep,inst⟩ := h.step.after
  have absent : k ∉ n.node.effect.patch.map Prod.fst := by
    rw [on_occurrence h]
    exact (by decide +kernel : ∀ i ∈ ["eventActors","actorZone"],
      i ∉ Event.onOccurrence.map Prod.fst) k given
  rw [(install_frame inst).2.2 _ (.inl (by rw [writes_names prep];exact absent))]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at given
  rcases given with rfl|rfl <;> exact (visible_lookup (by rfl) _).symm

theorem tracks (h : Announcement d root t a e s u n l ms env mid raw old post wire) :
    ∃ x, eval program.library (Source.view mid) env (Event.repeatFor Event.directPlan) = .ok x ∧
      u.now.lookup "eventTracks" = some x :=
  patch_at h.step h.edge (by rw [on_occurrence h]; exact List.mem_iff_getElem?.mpr ⟨17,rfl⟩)

theorem From301.fields (f : From301 d root a e x)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    x.now.lookup "eventKey" = some (.key "事件" key) ∧
    x.now.lookup "eventReal" = some (.b e.announced) ∧
    x.now.lookup "called" = some (.b false) ∧ x.now.lookup "day" = some (.n e.date) := by
  obtain ⟨s,u,n,l,ms,env,mid,raw,old,post,wire,h,_,keep⟩ := f.source init dec
  have patch := on_occurrence h
  obtain ⟨_,ev,val⟩ := patch_at h.step h.edge (k:="eventKey") (x:=Event.actual)
    (Agree.containsWrite_mem (by rw [patch];decide +kernel))
  rw [(h.item line).2.actual] at ev;cases ev
  obtain ⟨_,ok,passed⟩ := patch_at h.step h.edge (k:="eventReal") (x:=Event.passed)
    (Agree.containsWrite_mem (by rw [patch];decide +kernel))
  rw [h.actual] at ok;cases ok
  obtain ⟨_,b,called⟩ := patch_at h.step h.edge (k:="called") (x:=E.b false)
    (Agree.containsWrite_mem (by rw [patch];decide +kernel))
  rw [E.b,eval.eq_1] at b;cases b
  have day := kept_field h.edge (k:="day") (by
    have ok : program.nodes.all (fun n => n.point != 301 || stableField n "day") := by decide +kernel
    have byNode := List.all_eq_true.mp ok _ h.step.node
    rw [h.point,bne_self_eq_false,Bool.false_or] at byNode
    exact byNode)
  exact ⟨(keep.same _ (by decide)).trans val,(keep.same _ (by decide)).trans passed,
    (keep.same _ (by decide)).trans called,(keep.same _ (by decide)).trans (day.trans h.date)⟩

theorem From301.stored (f : From301 d root a e x)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) {P}
    (closed : Track.Closed P) (cat : P "") (valid : P key) : Track.Stored P x.now := by
  obtain ⟨s,u,n,l,ms,env,mid,raw,old,post,wire,h,_,keep⟩ := f.source init dec
  obtain ⟨xs,computed,read⟩ := tracks h
  exact (keep.tracks closed ⟨_,read,
    Track.repeated cat valid ((h.item line).2.actual _ _) computed⟩).1

theorem From301.people (f : From301 d root a e x)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (one : (Item.mk key actor).crowd = false) :
    ∃ xs, x.now.lookup "eventActors" = some (.many .seq cardT xs) ∧
      xs.Sublist ((Item.mk key actor).names.map (V.key "卡")) ∧
      Track.Width x.now = xs.length ∧
      x.now.lookup "actorZone" = some (.key "区域" "候场") ∧
      (e.announced = true ↔ xs ≠ []) := by
  obtain ⟨s,u,n,l,ms,env,mid,raw,old,post,wire,h,_,keep⟩ := f.source init dec
  have today := (h.item line).1
  obtain ⟨_,⟨choice,_,options,actors,get⟩,_,whereAt,look⟩ := h.inputs
  obtain ⟨input,arg,run⟩ := called_value at_actors actors
  have ordinary := today.collective actorLib [("区域",input)]
  rw [one] at ordinary
  change eval actorLib _ [("区域",input)] (E.cond (Rule.Event.crowd Rule.Event.actual)
    Rule.Event.noItems candidates) = _ at run
  rw [Death.eval_cond ordinary,if_neg (by decide)] at run
  unfold candidates at run
  obtain ⟨_,_,xs,list,rfl,sub⟩ := Ledger.keep_sublist run
  rw [today.multiple (actor_names dec init line one).1] at list
  cases list
  rw [Track.zone_at today one whereAt] at look
  have known := V.b.inj (Except.ok.inj (h.actual.symm.trans (passed_exact get look _ _)))
  obtain ⟨_,computed,saved⟩ := tracks h
  have all : Track.Stored (fun _ => True) u.now :=
    ⟨_,saved,Track.repeated trivial trivial ((h.item line).2.actual _ _) computed⟩
  obtain ⟨_,width⟩ := keep.tracks (by intro _ _ _ _;trivial) all
  obtain ⟨ys,_,rfl,size⟩ := Track.by_number get look computed
  rw [keep.same "actorZone" (by decide),shared h "actorZone" (by decide),look,
    keep.same "eventActors" (by decide),shared h "eventActors" (by decide),get,width]
  refine ⟨xs,rfl,sub,?_,rfl,?_⟩
  · rw [Track.Width,Invariant.items,saved];exact size
  · rw [known]
    cases xs <;> simp [boardNames]

end Joint.ModuleSupport.Origin.Incident
