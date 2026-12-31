import Protagonist.ModuleClockFlow

/-! 仅从原始 301 公告本身反查接收席权限，不对任意 Query 预设合法席名。
    同一真实原步的日期不变，因此其任意同批读点的旧日期都与父盘一致。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal.Evidence Rule.Casting Rule.Event.Evidence CastStage SlotRelation Origin
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

theorem audience_value {raw ms m} (h : messages raw = .ok ms) (mem : m ∈ ms) :
    ∃ a b, Has (.pair a (.pair (.key "文本" m.kind) b)) raw ∧ seats a = .ok m.audience := by
  cases raw <;> try contradiction
  rename_i kind t xs
  cases kind <;> try contradiction
  induction xs generalizing ms with
  | nil => cases h; contradiction
  | cons x xs ih =>
    rw [messages,List.mapM_cons] at h
    obtain ⟨_,one,rest⟩ := ok_bind h
    obtain ⟨tail,more,done⟩ := ok_bind rest
    cases done
    rcases List.mem_cons.mp mem with rfl|hit
    · split at one <;> try contradiction
      obtain ⟨_,e,r⟩ := ok_bind one
      obtain ⟨_,_,f⟩ := ok_bind r
      cases f
      exact ⟨_,_,⟨_,_,_,rfl,List.mem_cons_self ..⟩,e⟩
    · obtain ⟨a,b,⟨_,_,_,eq,m⟩,e⟩ := ih hit more
      cases eq
      exact ⟨a,b,⟨_,_,_,rfl,List.mem_cons_of_mem _ m⟩,e⟩

theorem audience_name {e lib s env x a k b}
    (shape : e = Event.publicResult ∨ e = receipt.cat Event.publicResult)
    (read : eval lib s env e = .ok x) (mem : Has (.pair a (.pair (.key "文本" k) b)) x) :
    k ≠ "事件" ∨ seats a = .ok Delta.who := by
  have sent : (k ≠ "事件" ∧ k ≠ "盘面") ∨
      ∃ y, eval lib s env Event.publicResult = .ok y ∧ Has (.pair a (.pair (.key "文本" k) b)) y := by
    rcases shape with rfl|rfl
    · exact Or.inr ⟨_,read,mem⟩
    rcases from_cat read mem with ⟨_,h,m⟩|other
    · exact Or.inl (clean_name (inspected (e := receipt) (by decide +kernel) h) m)
    · exact Or.inr other
  rcases sent with left|⟨_,ev,has⟩
  · exact Or.inl left.1
  rcases from_cat (l := brief) (r := basis) ev has with ⟨_,h,m⟩|⟨_,h,m⟩
  · rw [brief,Death.announce,E.one,eval.eq_4] at h
    obtain ⟨_,one,out⟩ := ok_bind h
    cases out
    obtain ⟨_,_,_,eq,hit⟩ := m
    cases eq
    cases List.mem_singleton.mp hit
    obtain ⟨_,_,who,row,eq⟩ := Event.Routes.pair_run one
    cases eq
    rw [Death.everyone,eval.eq_1] at who
    cases who
    exact Or.inr rfl
  · exact Or.inl (clean_name (inspected (e := basis) (by decide +kernel) h) m).1

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {u : Read}

theorem event_seat (mem : u ∈ slice s a ms) (kind : u.kind = "事件")
    (pos : n.node.point = 301)
    (h : FromStep s n l ms env mid raw old post wire) : a ∈ who := by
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
  obtain ⟨_,_,rawMember,decoded⟩ := audience_value h.decoded (List.mem_filter.mp valid).1
  have public := (audience_name (at_301 h.node pos).2.2 h.read rawMember).resolve_left (fun ne => ne k)
  rw [public] at decoded
  rw [Except.ok.inj decoded]
  exact List.contains_iff_mem.mp (List.mem_filter.mp valid).2

theorem day_301 (h : FromStep s n l ms env mid raw old post wire)
    (pos : n.node.point = 301) : post.now.lookup "day" = s.now.lookup "day" := by
  have all : Round.program.nodes.all (fun v =>
      v.point != 301 || !(v.effect.patch.map Prod.fst).contains "day") = true := by decide +kernel
  have ok := List.all_eq_true.mp all _ h.node
  obtain ⟨_,w,p⟩ := h.after
  refine Eq.trans ((install_frame p).2.2 _ (.inl ?_)) (h.frame (at_301 h.node pos).1)
  rw [writes_names w]
  simpa [pos] using ok

theorem date_synced {j : Lean.Json} (init : Start q j root) (safe : Intact root) (a : String) :
    DateSynced root a := by
  intro s n l ms u reach norm pos lab sent mem kind
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 reach norm lab sent
  have seat := event_seat mem kind pos h
  have blank : root.log = [] := by
    have eq := restore_path init (show replay Round.program root [] = .ok root from rfl)
    simpa using eq
  have oldTime := received_time init.1 blank reach seat safe
  obtain ⟨newTime,both⟩ := step_clock init.1 reach norm lab h seat safe _ oldTime
  rcases both _ _ mem with before|after
  · rw [before]
    exact oldTime.2.1
  · rw [after,← day_301 h pos]
    exact newTime.2.1

theorem keep_from_intact {v : Joint.View} {vs : Target} {ls : List Label}
    (cols : q.target = v :: vs) (init : Start q (d.json r g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (m : q.header.m ≠ "FS") (dec : Decoded r g cap i d) (safe : Intact root)
    (living : ∀ e ∈ (observed t q v).events, ∀ u, InBatch e u →
      ∀ a ∈ u.prior.living, a ∈ g.names ∨ a = "临时工？")
    (row : FullRow (observed t q v) r g d) :
    ObservationSupport g d (Session.observations q) :=
  keep_from_events cols init run hit m dec (date_synced init safe _) living row

end Joint.ModuleSupport.Delta
