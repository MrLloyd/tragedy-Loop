import Protagonist.ModulePlacedTrace

/-! 逐步接回同一前置写后的快照、原消息及授权观测。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost
  Rule.Deal.Evidence Rule.Progress Rule.Round SlotRelation CastStage Rule.Event.Evidence Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 1900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {r : Read}

theorem patch_at (h : FromStep s n l ms env mid raw old post wire)
    (ran : execute program s n l = .ok t) {k x} (written : (k,x) ∈ n.node.effect.patch) :
    ∃ value, eval program.library (Rule.Source.view mid) env x = .ok value ∧
      t.now.lookup k = some value := by
  obtain ⟨args,bound,rfl⟩ := h.values
  obtain ⟨rows,atMid,value,pre,inst,ev,read⟩ := commit_lookup ran bound written
  obtain ⟨before,earlier,got⟩ := h.before
  rw [earlier] at pre;cases pre
  rw [got] at inst;cases inst
  rw [Rule.Source.actual_view h.node] at ev
  exact ⟨_,ev,read⟩

structure CalendarAt (s : State) (snap : Snapshot) : Prop where
  loop : snap.now.lookup "loop" = some (.n (loopN s))
  day : snap.now.lookup "day" = some (.n (dayN s))
  days : snap.now.lookup "days" = some (.n (daysN s))
  keys : snap.now.lookup "keyDays" = some (.many .seq .nat (Invariant.items s.now "keyDays"))

def timePrior (n : Node) := ["loop","day","days","keyDays"].all (Rule.Source.prior n)
def timeFixed (n : Node) := ["loop","day"].all (stableField n)
def keyWrites (n : Node) := sourcesKey.contains n.point || [203,204,212,215,217].contains n.point

theorem timeQuiet : program.nodes.all (fun n => !keyWrites n || (timePrior n && timeFixed n)) :=
  by decide +kernel

theorem time_usable (h : FromStep s n l ms env mid raw old post wire)
    (full : Complete program.schema (snapshot s)) (source : keyWrites n.node) :
    CalendarAt s (Rule.Source.view mid) ∧ timeFixed n.node := by
  have good := List.all_eq_true.mp timeQuiet _ h.node
  simp only [source,Bool.not_true,Bool.false_or,Bool.and_eq_true] at good
  have access {k ty} (visible : grant program.schema 310 .now k = some ty)
      (member : k ∈ ["loop","day","days","keyDays"]) :
      (Rule.Source.view mid).now.lookup k = s.now.lookup k :=
    (visible_lookup visible _).trans (h.frame (List.all_eq_true.mp good.1 _ member))
  refine ⟨⟨?_,?_,?_,?_⟩,good.2⟩
  · have ok : grant program.schema 310 .now "loop" = some .nat := by decide +kernel
    exact (access ok (by decide)).trans (read_nat full ok)
  · have ok : grant program.schema 310 .now "day" = some .nat := by decide +kernel
    exact (access ok (by decide)).trans (read_nat full ok)
  · have ok : grant program.schema 310 .now "days" = some .nat := by decide +kernel
    exact (access ok (by decide)).trans (read_nat full ok)
  · obtain ⟨_,read,typed⟩ := full.1 "keyDays" _ rfl
    obtain ⟨_,rfl,_⟩ := typed_many typed
    simp only [snapshot] at read
    rw [access (ty := .many .seq .nat) (by decide +kernel) (by decide),Invariant.items,read]

def rawKey (a : String) (old : List Message) :=
  ∃ m ∈ old, a ∈ m.audience ∧ m.kind = "揭示" ∧ m.args[1]? = some "密钥"

theorem raw_forward (h : FromStep s n l ms env mid raw old post wire)
    (hit : rawKey a old) : ∃ r ∈ slice s a ms, isKey r := by
  obtain ⟨m,mem,auth,label,key⟩ := hit
  have actual : ("揭示",m.args) ∈ Action.receipts a ms := by
    rw [(Action.published h.decoded h.publish h.published a).1]
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_map.mpr
      ⟨m,List.mem_filter.mpr ⟨mem,List.contains_iff_mem.mpr auth⟩,rfl⟩,?_⟩,rfl⟩
    rw [label];rfl
  have shown := (List.mem_filter.mp actual).1
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem shown
  exact ⟨_,(records_iff _ _ _ _).mpr ⟨pre,_,tail,eq,rfl⟩,rfl,key⟩

theorem raw_backward (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s)
    (h : FromStep s n l ms env mid raw old post wire)
    (mem : r ∈ slice s a ms) (hit : isKey r) : rawKey a old := by
  have active : Action.relevant r.msg = true := by
    rw [Action.relevant,show r.msg.1 = "揭示" from hit.1];rfl
  obtain ⟨_,m,seen,auth,kind,eq⟩ := Tagged.receipt init prev h mem active
  rw [kind,hit.1] at eq
  exact ⟨m,seen,auth,kind.trans hit.1,by have e := hit.2;rw [←eq] at e;exact e⟩

theorem witnessed (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (auth : a ∈ who) (prev : Reach program root s)
    (act : ActualStep s t n l ms) (h : FromStep s n l ms env mid raw old post wire)
    (fixed : timeFixed n.node) (k : Nat) :
    announcedAt (slice s a ms) (loopN s) k ↔ rawKey a old ∧ dayN s + 1 = k := by
  have earlier := received_time init (Finale.initial_control init).1 prev auth safe
  have later := received_time init (Finale.initial_control init).1 (.extend prev act.edge) auth safe
  obtain ⟨_,_,_,e⟩ := act.transit init prev
  have date {r} (mem : r ∈ slice s a ms) :
      r.prior.cycle = loopN s ∧ r.prior.day = dayN s := by
    rcases (step_clock init prev act.norm act.lab h auth safe _ earlier).2 _ _ mem with old | new
    · rw [old,loopN,dayN,Invariant.nat,Invariant.nat,earlier.1,earlier.2.1]
      exact ⟨rfl,rfl⟩
    · have c := e.unchanged (k := "loop") (List.all_eq_true.mp fixed _ (by decide))
      have d := e.unchanged (k := "day") (List.all_eq_true.mp fixed _ (by decide))
      rw [loopN,dayN,Invariant.nat,Invariant.nat,←c,←d,later.1,later.2.1]
      rw [h.recorded act.ran,Received,visible_record,List.foldl_append,new]
      exact ⟨rfl,rfl⟩
  constructor
  · rintro ⟨r,mem,good,_,next⟩
    exact ⟨raw_backward init prev h mem good,by rw [←(date mem).2,next]⟩
  · rintro ⟨ok,day⟩
    obtain ⟨r,mem,good⟩ := raw_forward h ok
    exact ⟨r,mem,good,(date mem).1,by rw [(date mem).2,day]⟩

end Joint.ModuleSupport.Delta
