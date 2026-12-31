import Protagonist.ModuleReadDate

/-! 任意实际读取到的事件公告都定位回原 301 的同一中盘、真实日和标题。
    不要求先验的分段、发生状态或幕后选择。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal.Evidence Rule.Casting Rule.Event.Evidence CastStage SlotRelation
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

theorem title_args {lib snap env title b xs}
    (name : eval lib snap env Event.publicName = .ok (.key "文本" title))
    (read : eval lib snap env (Deal.fields [Event.publicName,
      .cond Event.passed (txt "发生") (txt "未发生")]) = .ok b)
    (decoded : Machine.keys "文本" b = .ok xs) :
    xs = [title,"发生"] ∨ xs = [title,"未发生"] := by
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
    all_goals cases read; cases decoded; first | exact Or.inl rfl | exact Or.inr rfl

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {u : Read}

theorem original_event (mem : u ∈ slice s a ms) (kind : u.kind = "事件")
    (h : FromStep s n l ms env mid raw old post wire) :
    ∃ m ∈ old, m.kind = "事件" ∧ m.args = u.msg.2 := by
  have visibleMsg : u.msg ∈ (project a ms).map canon := by
    obtain ⟨pre,x,post,e,rfl⟩ := (records_iff _ _ _ _).mp mem
    simp [e]
  have seen : u.msg ∈ Action.receipts a ms := by
    refine List.mem_filter.mpr ⟨visibleMsg,?_⟩
    unfold Read.kind at kind
    rw [Action.relevant,kind]
    rfl
  rw [(Action.published h.decoded h.publish h.published a).1] at seen
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp (List.mem_filter.mp seen).1
  obtain ⟨m,valid,tag⟩ := List.mem_map.mp hx
  have k : m.kind = "事件" := by
    change u.msg.1 = _ at kind
    rwa [← eq,← tag] at kind
  refine ⟨m,(List.mem_filter.mp valid).1,k,?_⟩
  rw [← eq,← tag]
  simp only [k]
  rfl

theorem actual_event (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (use : ActualRead root t a u) (kind : u.kind = "事件") :
    ∃ s v n l ms k title, Reach Round.program root s ∧ normalize Round.program s = .ok (some n) ∧
      n.node.point = 301 ∧ l ∈ n.labels ∧ execute Round.program s n l = .ok v ∧
      EffectSupport.published s n l.values = .ok ms ∧ u ∈ slice s a ms ∧ Reach Round.program v t ∧
      s.now.lookup "day" = some (.n k) ∧ Scheduled d k title ∧
      (u.msg.2 = [title,"发生"] ∨ u.msg.2 = [title,"未发生"]) := by
  obtain ⟨s,v,n,l,ms,prev,norm,lab,ran,sent,mem,next⟩ := use
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 prev norm lab sent
  obtain ⟨m,inside,key,eq⟩ := original_event mem kind h
  rcases h.names init.1 prev inside with no|⟨pos,_,_,read,decoded⟩
  · exact False.elim (no.1 key)
  obtain ⟨k,title,day,sched,public⟩ := h.public_title init dec prev norm pos
  exact ⟨s,v,n,l,ms,k,title,prev,norm,pos,lab,ran,sent,mem,next,day,sched,
    eq ▸ title_args public read decoded⟩

/-- 尚待 F4 盘差层单独给出的同步量。只读取真实步 301 的公告前日期。 -/
def DateSynced (root : State) (a : String) : Prop :=
  ∀ s n l ms r, Reach Round.program root s → normalize Round.program s = .ok (some n) →
    n.node.point = 301 → l ∈ n.labels → EffectSupport.published s n l.values = .ok ms →
    r ∈ slice s a ms → r.kind = "事件" → s.now.lookup "day" = some (.n r.prior.day)

theorem observed_events {v : Joint.View} {vs : Target} {ls : List Label}
    (cols : q.target = v :: vs) (init : Start q (d.json r g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (dec : Decoded r g cap i d) (sync : DateSynced root v.seat) :
    ∀ e ∈ (observed t q v).events, Scheduled d e.date e.code := by
  intro e mem
  have read : Reads (prepare q) e.start := by
    rw [prepare_of_exact cols hit]
    exact Or.inr ⟨e,List.mem_append_left _ (List.mem_append_left _ mem),Or.inl rfl⟩
  have kind : e.start.kind = "事件" := by
    obtain ⟨_,_,_,_,test,eq⟩ := (sections_iff (fun r => r.kind == "事件") _ _).mp mem
    rw [eq]
    exact beq_iff_eq.mp test
  obtain ⟨_,_,_,_,_,prev,norm,lab,ran,sent,member,next,_⟩ := replay_reads cols init run hit read
  obtain ⟨_,_,_,_,_,k,title,pre,active,pos,legal,_,published,loc,_,day,ok,args⟩ :=
    actual_event init dec (a := v.seat) (t := t) ⟨_,_,_,_,_,prev,norm,lab,ran,sent,member,next⟩ kind
  have eq := sync _ _ _ _ _ pre active pos legal published loc kind
  rw [eq] at day
  cases day
  rcases args with yes|no
  · simpa [Section.date,Section.code,yes] using ok
  · simpa [Section.date,Section.code,no] using ok

theorem keep_from_events {v : Joint.View} {vs : Target} {ls : List Label}
    (cols : q.target = v :: vs) (init : Start q (d.json r g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (m : q.header.m ≠ "FS") (dec : Decoded r g cap i d) (sync : DateSynced root v.seat)
    (living : ∀ e ∈ (observed t q v).events, ∀ u, InBatch e u →
      ∀ a ∈ u.prior.living, a ∈ g.names ∨ a = "临时工？")
    (row : FullRow (observed t q v) r g d) :
    ObservationSupport g d (Session.observations q) :=
  keep_from_header cols init hit m dec (observed_events cols init run hit dec sync) living row

end Joint.ModuleSupport.Origin
