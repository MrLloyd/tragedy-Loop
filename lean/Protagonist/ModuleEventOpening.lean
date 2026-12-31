import Protagonist.ModuleEventMenu

/-! 任意真实重放的事件公告都有同一个日历项，且该项满足 301
    发生传播条件。含未观察到结算结果、未结束本日和跨轮前缀。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence SlotRelation CastStage Real Delta
open Rule.Casting hiding card
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {e : Section} {note key actor : String}

variable {snap : Snapshot} {p : Panel} {w : Row} {x : String} {z : V} {item : Item}


theorem Announcement.geographic (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    {choice : E} (source : choice = Rule.Event.detectiveOrigin ∨ choice = Flow.x)
    (read : eval Round.program.library (Source.view (snapshot s)) env choice = .ok z) :
    ∃ area, z = .key "区域" area ∧ InRange e.start.prior area := by
  have b := h.at_board dec init
  let snap := Source.view (snapshot s)
  let home := e.start.prior.zone "大人物"
  have normal (ctx : Row) : eval Round.program.library snap ctx Rule.Event.detectiveOrigin =
      .ok (.key "区域" home) :=
    b.region (k:="实区") (by decide) (by decide) (as_card _ _ _)
  have direct (ctx : Row)
      (actual : eval Round.program.library snap ctx Rule.Event.detectiveOrigin = .ok z) :
      ∃ area, z = .key "区域" area ∧ InRange e.start.prior area :=
    ⟨_,Except.ok.inj (actual.symm.trans (normal _)),fun _ _ => .inl rfl⟩
  rcases source with rfl|rfl
  · exact direct env read
  obtain ⟨_,run,inside⟩ := h.selected_input init read
  obtain ⟨_,run,inside⟩ := Source.cast_mem run inside
  obtain ⟨_,run,inside⟩ := Source.cast_mem run inside
  rcases from_cat run inside with ⟨_,one,found⟩|⟨_,other,found⟩
  · exact direct [] (one_run one found)
  have chief := as_card (env:=[]) Round.program.library snap "大人物"
  have same := cmp chief chief
  rw [Death.eval_cond same,if_pos (by decide)] at other
  have equal := one_run other found
  obtain ⟨_,got,typed⟩ := b.full "territory" _ rfl
  have visible := (visible_lookup (show grant Round.program.schema 310 .now "territory" =
    some (.opt areaT) from rfl) s.now).trans got
  have whereAt := normal []
  unfold Rule.Event.detectiveOrigin at whereAt
  rw [Casting.get,eval.eq_5,field_now visible,whereAt] at equal
  rcases typed_opt typed with rfl|⟨_,rfl,ty⟩
  · cases equal; exact ⟨_,rfl,fun _ _ => .inl rfl⟩
  obtain ⟨area,rfl⟩ := typed_key ty
  cases equal
  have land : Land s.now e.start.prior := by
    rw [h.prior];exact Land.reachable init.1 h.pre h.seat (intact_origin dec init)
  exact ⟨_,rfl,fun name present =>
    .inr ((V.key.inj (V.just.inj (Option.some.inj (got.symm.trans (land _ present).2)))).2)⟩

theorem Announcement.entry (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    entryOK (exactScope r g d) e ⟨key,actor⟩ = true := by
  cases crowd : (Item.mk key actor).crowd with
  | true => exact h.group dec init line crowd
  | false =>
    obtain ⟨_,_,choice,read,hit⟩ := h.individual dec init line crowd
    obtain ⟨area,rfl,loc⟩ := h.geographic dec init choice read
    exact h.entry_of_range dec init loaded (h.trial_view dec init line crowd) crowd loc hit

theorem verified_entry {v : Joint.View} (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (reach : Reach Round.program root t) (mem : e ∈ (observed t q v).events)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    entryOK (exactScope r g d) e ⟨key,actor⟩ = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := event_section init dec reach mem
  exact h.entry dec init loaded line

end Joint.ModuleSupport.Origin
