import Protagonist.ModuleEndOccurrence

/-! 同一授权者收到这一整步的事件公告，当且仅当当天以同一结果追加。
    一个读取项可以从本步的任一侧定位，发生记录总取前盘的循环号。 -/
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


namespace HistoryAt
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}

theorem occurrence_read (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (safe : Intact root) (seat : a ∈ who)
    (prev : Reach Round.program root s)
    (step : FromStep s n l ms env mid raw old post wire) (point : n.node.point = 301)
    (name : eval Round.program.library (Rule.Source.view mid) env Event.publicName = .ok (.key "文本" title))
    {flag : Bool} (read : eval Round.program.library (Rule.Source.view mid) env Event.passed = .ok (.b flag)) :
    Occurs (slice s a ms) (loopN s) k ↔ title = k ∧ flag = true := by
  constructor
  · rintro ⟨b,mem,kind,_,eq,yes⟩
    obtain ⟨m,inside,tag,fields⟩ := original_event mem kind step
    obtain ⟨_,_,_,run,decoded⟩ := (step.names init prev inside).resolve_left (fun bad => bad.1 tag)
    rw [Rule.Source.actual_view step.node] at run
    obtain ⟨first,actual⟩ := passed_title name run decoded
    rw [fields,yes,read] at actual
    rw [fields] at first
    exact ⟨first.symm.trans eq,(V.b.inj (Except.ok.inj actual)).trans rfl⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨b,m,eq⟩ := delivered_301 step point seat name read
    have kind : b.kind = "事件" := congrArg Prod.fst eq
    refine ⟨b,m,kind,?_,by rw [eq];rfl,by rw [eq];rfl⟩
    rw [step.event_prior init prev m kind,loopN,Invariant.nat,
      (received_time init (Finale.initial_control init).1 prev seat safe).1]

theorem entry_added (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ who) (prev : Reach Round.program root s) (act : ActualStep s t n l ms) :
    n.node.key ≠ "复原" →
    (Entry d t title ↔ Entry d s title ∨ Occurs (slice s a ms) (loopN s) title) := by
  intro other
  obtain ⟨_,_,_,leg⟩ := act.transit init.1 prev
  by_cases point : n.node.point = 301
  · obtain ⟨_,_,_,_,_,_,step⟩ := from_step init.1 prev act.norm act.lab act.sent
    obtain ⟨num,name,date,line,read⟩ := step.public_title init dec prev act.norm point
    rw [Rule.Source.actual_view step.node] at read
    obtain ⟨flag,test,held⟩ := real_write init.1 prev step act.ran point date
    rw [occurrence_read init.1 (intact_origin dec init) seat prev step point read test]
    constructor
    · rintro ⟨k,m,schedule⟩
      rcases (held k).mp m with known|⟨rfl,yes⟩
      · exact .inl ⟨_,known,schedule⟩
      obtain ⟨_,_,_,look⟩ := line
      obtain ⟨_,_,_,seen⟩ := schedule
      exact .inr ⟨(Prod.mk.inj (Option.some.inj (look.symm.trans seen))).1,yes⟩
    · rintro (⟨k,m,schedule⟩|⟨rfl,yes⟩)
      · exact ⟨_,(held k).mpr (.inl m),schedule⟩
      · exact ⟨_,(held num).mpr (.inr ⟨rfl,yes⟩),line⟩
  · have known := List.all_eq_true.mp occurrence_nodes _ leg.mem
    simp only [beq_iff_eq,if_neg point,if_neg other] at known
    have none : ¬ Occurs (slice s a ms) (loopN s) title := by
      rintro ⟨_,m,kind,_⟩
      exact point (event_point init.1 prev act m kind)
    simp only [none,or_false,Entry,Stored,Invariant.items,leg.unchanged known]

theorem journal_step (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ who) (prev : Reach Round.program root s) (act : ActualStep s t n l ms)
    (step : n.node.key ≠ "复原") (loop : loopN t = loopN s)
    (before : Journal d s a) : Journal d t a := by
  intro title
  rw [act.rows,loop,entry_added dec init seat prev act step,← before]
  simp only [Occurs,List.mem_append,or_and_right,exists_or]

end HistoryAt

end Joint.ModuleSupport.Delta
