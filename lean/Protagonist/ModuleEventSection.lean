import Protagonist.ModulePhaseSection
import Protagonist.ModuleActual301

/-! 段首直接接回同一步公开的 301 求值。公告先于同批盘差；
    该步保持阶段，故同批尾全部属于正文。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Machine Rule.Space.Safety Rule.Deal.Evidence Rule.Event.Evidence
  Rule.Casting CastStage SlotRelation Delta
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s t u x : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {e : Section} {v : Joint.View}

theorem hop_301 (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    {pre tail : List Read} (path : Reach Round.program root s)
    (hop : Hop a s u (pre ++ e.start :: tail)) (kind : e.start.kind = "事件") :
    ∃ n l ms env mid raw old post wire,
      Announcement d root u a e s u n l ms env mid raw old post wire ∧
      pre ++ e.start :: tail = slice s a ms := by
  obtain ⟨n,l,ms,norm,legal,ran,sent,rows⟩ := hop.ran
  have member : e.start ∈ slice s a ms := rows ▸ (by simp)
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 path norm legal sent
  obtain ⟨m,inside,key,eq⟩ := original_event member kind h
  rcases h.names init.1 path inside with no|⟨pos,_,_,args,decoded⟩
  · exact False.elim (no.1 key)
  obtain ⟨k,title,_,_,name⟩ := h.public_title init dec path norm pos
  have dayOk := date_synced init (intact_origin dec init) _ _ _ _ _ _ path norm pos legal sent member kind
  have passed := (passed_title name args decoded).2
  rw [eq,Rule.Source.actual_view h.node] at passed
  exact ⟨_,_,_,_,_,_,_,_,_,⟨path,norm,pos,legal,ran,sent,member,.initial,h,
    event_seat member kind pos h,kind,h.event_prior init.1 path member kind,dayOk,
    held_calendar init dec path,passed⟩,rows⟩

theorem Announcement.kept (h : Announcement d root t a e s u n l ms env mid raw old post wire) :
    u.now.lookup "phase" = s.now.lookup "phase" := by
  have keys : Round.program.nodes.all (fun v => v.point != 301 ||
      (Rule.Source.prior v "phase" && !(v.effect.patch.map Prod.fst).contains "phase")) = true := by
    decide +kernel
  have known := List.all_eq_true.mp keys _ h.step.node
  simp only [h.point,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
    Bool.not_eq_true',List.contains_iff_mem,Bool.eq_false_iff] at known
  obtain ⟨_,w,put⟩ := h.step.after
  rw [h.step.recorded h.edge]
  exact ((install_frame put).2.2 _ (.inl (by rw [writes_names w];simpa using known.2))).trans
    (h.step.frame known.1)

theorem event_section (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root t) (mem : e ∈ (observed t q v).events) :
    ∃ s u x pre tail middle late n l ms env mid raw old post wire,
      PhaseSection root t v.seat e s u x pre tail middle late ∧
      Announcement d root u v.seat e s u n l ms env mid raw old post wire ∧
      pre ++ e.start :: tail = slice s v.seat ms ∧ e.start.post = e.start.prior := by
  have valid : e ∈ sections (·.kind == "事件") (records {} 0 (visible t v.seat)) := by
    unfold observed at mem
    split at mem
    · contradiction
    · exact mem
  have kind : e.start.kind = "事件" := by
    obtain ⟨_,_,_,_,test,eq⟩ := (sections_iff _ _ _).mp valid
    rw [eq]; exact beq_iff_eq.mp test
  have safe := intact_origin dec init
  have ok : ∀ s u pre tail, Reach Round.program root s →
      Hop v.seat s u (pre ++ e.start :: tail) →
      v.seat ∈ who ∧ e.start.prior = Received s v.seat ∧ Unchanged tail := by
    intro s u pre tail path hop
    obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := hop_301 init dec path hop kind
    have prior := (received_time init.1 (Finale.initial_control init.1).1 path h.seat safe).2.2
    obtain ⟨_,edge⟩ := hop.real
    have later := (received_time init.1 (Finale.initial_control init.1).1
      (.extend path edge) h.seat safe).2.2
    rw [h.kept,prior] at later
    have stable := hop.unchanged init.1 path safe (V.key.inj (Option.some.inj later.symm)).2
    exact ⟨h.seat,h.prior,fun x m => stable _ (List.mem_append_right _ (List.mem_cons_of_mem _ m))⟩
  obtain ⟨s,u,x,pre,tail,middle,late,h⟩ := phase_section init.1 reach safe valid ok
  obtain ⟨_,_,_,_,_,_,_,_,_,act,eq⟩ := hop_301 init dec h.pre h.entry kind
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,act,eq,
    unchanged_read act.inside (by rw [kind]; decide)⟩

end Joint.ModuleSupport.Origin
