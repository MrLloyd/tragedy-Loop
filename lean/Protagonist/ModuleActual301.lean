import Protagonist.ModuleRawOrder

/-! 真日期项包含公开题、说明、隐藏事件键和真实当事者。标题与
    当天原式的结果只读取同一个 301 中盘，绝不倒过来按公开名查键。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal.Evidence Rule.Casting Rule.Event.Evidence CastStage SlotRelation Delta
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

theorem passed_title {lib snap env title b xs}
    (name : eval lib snap env Event.publicName = .ok (.key "文本" title))
    (read : eval lib snap env (Deal.fields [Event.publicName,
      .cond Event.passed (txt "发生") (txt "未发生")]) = .ok b)
    (decoded : Machine.keys "文本" b = .ok xs) :
    xs.head?.getD "" = title ∧
    eval lib snap env Event.passed = .ok (.b (xs[1]? == some "发生")) := by
  cases e : eval lib snap env Event.passed with
  | error =>
    simp only [Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,E.empty,eval.eq_5,
      eval.eq_4,eval.eq_1,eval.eq_6,name,e,Bind.bind,Except.bind] at read
    contradiction
  | ok v =>
    cases v <;> try rename_i flag;cases flag
    all_goals
      simp only [Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,E.empty,txt,E.key,
        eval.eq_5,eval.eq_4,eval.eq_1,eval.eq_6,name,e,Bind.bind,Except.bind] at read
      try contradiction
    all_goals cases read; cases decoded; exact ⟨rfl,rfl⟩

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {e : Section} {note key actor : String}

theorem exact_today {snap : Snapshot} {k : Nat} {title : String}
    (read : snap.now.lookup "day" = some (.n k))
    (cal : snap.now.lookup "calendar" = some (.many .seq dayT (d.ordered.map day)))
    (line : d.ordered.lookup k = some (title,note,key,actor)) (lib : Library) (env : Row) :
    eval lib snap env Event.today = .ok (day (k,title,note,key,actor)) := by
  obtain ⟨pre,tail,eq,earlier⟩ := List.lookup_eq_some_iff.mp line
  have none : pre.filter (fun x => x.1 == k) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x mem
    exact Bool.eq_false_iff.mp <| beq_eq_false_iff_ne.mpr (fun h => by
      have neq := earlier x mem
      exact bne_iff_ne.mp neq h.symm)
  rw [Event.today,Event.head,Casting.get,nth,E.n,eval.eq_5,eval.eq_5,atDate read cal]
  rw [todayRows,eq,List.filter_append,none,List.filter_cons,beq_self_eq_true,if_pos rfl,
    List.nil_append,List.map_cons,eval.eq_1]
  simp only [Event.dayEmpty,Event.missing,Casting.event,txt,E.key,E.pair,E.n,eval.eq_1,eval.eq_5,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply]
  rfl

structure Announcement (d : Digits) (root t : State) (a : String) (e : Section)
    (s u : State) (n : Normal) (l : Label) (ms : List Message)
    (env : Row) (mid : Snapshot) (raw : V) (old : List Message) (post : Snapshot) (wire : V) : Prop where
  pre : Reach Round.program root s
  norm : normalize Round.program s = .ok (some n)
  point : n.node.point = 301
  legal : l ∈ n.labels
  edge : execute Round.program s n l = .ok u
  sent : EffectSupport.published s n l.values = .ok ms
  inside : e.start ∈ slice s a ms
  next : Reach Round.program u t
  step : FromStep s n l ms env mid raw old post wire
  seat : a ∈ who
  kind : e.start.kind = "事件"
  prior : e.start.prior = Received s a
  date : s.now.lookup "day" = some (.n e.date)
  cal : s.now.lookup "calendar" = some (.many .seq dayT (d.ordered.map day))
  actual : eval Round.program.library (Rule.Source.view mid) env Event.passed = .ok (.b e.announced)

variable {u : State}

theorem Announcement.today (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (lib : Library) (arg : Row) :
    let today := day (e.date,e.code,note,key,actor)
    eval lib (Rule.Source.view (snapshot s)) arg Event.today = .ok today ∧
    eval lib (Rule.Source.view mid) arg Event.today = .ok today := by
  have dg : grant Round.program.schema 310 .now "day" = some .nat := by rfl
  have cg : grant Round.program.schema 310 .now "calendar" = some (seqT dayT) := by rfl
  obtain ⟨_,_,put⟩ := h.step.before
  have fixed : allow Round.program.schema n.node.point "calendar" = none :=
    Invariant.no_config_write _ _ _ (by decide) _
  constructor
  · apply exact_today _ _ line
    · rw [Source.view,restrict,visible_lookup dg];exact h.date
    · rw [Source.view,restrict,visible_lookup cg];exact h.cal
  · apply exact_today _ _ line
    · rw [Source.view,restrict,visible_lookup dg,h.step.frame (at_301 h.step.node h.point).1,h.date]
    · rw [Source.view,restrict,visible_lookup cg,(install_frame put).2.2 _ (.inr fixed)]; exact h.cal

theorem announced_at {v : Joint.View} {vs : Target} {ls : List Label}
    (cols : q.target = v :: vs) (init : Start q (d.json r g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (dec : Decoded r g cap i d) (mem : e ∈ (observed t q v).events) :
    ∃ s u n l ms env mid raw old post wire,
      Announcement d root t v.seat e s u n l ms env mid raw old post wire := by
  have read : Reads (prepare q) e.start := by
    rw [prepare_of_exact cols hit]
    exact Or.inr ⟨e,List.mem_append_left _ (List.mem_append_left _ mem),Or.inl rfl⟩
  have kind : e.start.kind = "事件" := by
    obtain ⟨_,_,_,_,test,eq⟩ := (sections_iff (fun r => r.kind == "事件") _ _).mp mem
    rw [eq]
    exact beq_iff_eq.mp test
  obtain ⟨s,u,n,l,ms,pre,norm,legal,ran,sent,member,next,_⟩ := replay_reads cols init run hit read
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 pre norm legal sent
  obtain ⟨m,inside,key,eq⟩ := original_event member kind h
  rcases h.names init.1 pre inside with no|⟨pos,_,_,args,decoded⟩
  · exact False.elim (no.1 key)
  obtain ⟨k,title,_,_,name⟩ := h.public_title init dec pre norm pos
  have dayOk := date_synced init (intact_origin dec init) _ _ _ _ _ _ pre norm pos legal sent member kind
  have passed := (passed_title name args decoded).2
  rw [eq,actual_view h.node] at passed
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,pre,norm,pos,legal,ran,sent,member,next,h,
    event_seat member kind pos h,kind,h.event_prior init.1 pre member kind,dayOk,
    held_calendar init dec pre,passed⟩

end Joint.ModuleSupport.Origin
