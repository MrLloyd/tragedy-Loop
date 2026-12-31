import Protagonist.ModuleRawName

/-! 以真实 301 的守卫排除空日。公告取当日公开名，不以事件键重新查询
    目录，从而保留 MZ.E3 替代名。中盘预写不能变更日期或制作日历。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal.Evidence Rule.Casting Rule.Event.Evidence CastStage SlotRelation
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

def todayRows (ds : Make.Calendar) (k : Nat) := ds.filter (fun x => x.1 == k)
def collectDate (lib : Library) (snap : Snapshot) (env : Row) (a x : V) :=
  eval lib snap (("日",x)::("累计.日",a)::env)
    ((acc "日").cat (.cond ((v "日").first.eq (f "day")) (.one .seq (v "日")) (.empty .seq dayT)))

theorem date_fold (lib : Library) (snap : Snapshot) (env : Row) (ds : Make.Calendar) (k : Nat)
    (read : snap.now.lookup "day" = some (.n k)) (vs : List V) :
    (ds.map day).foldlM (collectDate lib snap env) (.many .seq dayT vs) =
      .ok (.many .seq dayT (vs ++ (todayRows ds k).map day)) := by
  induction ds generalizing vs with
  | nil => simp [todayRows];rfl
  | cons x xs ih =>
    have one : collectDate lib snap env (.many .seq dayT vs) (day x) =
        .ok (.many .seq dayT (vs ++ if x.1 == k then [day x] else [])) := by
      rw [collectDate,E.cat,eval.eq_5,eval.eq_6,E.eq,eval.eq_5,field_now read]
      by_cases eq : x.1 = k <;>
        simp [day,acc,v,E.first,E.one,E.empty,eval,need,List.lookup_cons,Bind.bind,Except.bind,
          Pure.pure,Except.pure,Unary.apply,Binary.apply,V.pack,arrange,eq]
    rw [List.map_cons,List.foldlM_cons,one]
    have tail := ih (vs ++ if x.1 == k then [day x] else [])
    rw [List.append_assoc] at tail
    cases h : x.1 == k <;> simpa only [todayRows,List.filter_cons,h,Bool.false_eq_true,↓reduceIte,
      List.map_cons,List.cons_append,List.nil_append] using tail

theorem atDate {snap : Snapshot} {ds : Make.Calendar} {k : Nat}
    (read : snap.now.lookup "day" = some (.n k))
    (calendar : snap.now.lookup "calendar" = some (.many .seq dayT (ds.map day)))
    (lib : Library) (env : Row) :
    eval lib snap env Stock.eventAt = .ok (.many .seq dayT ((todayRows ds k).map day)) := by
  rw [Stock.eventAt,Casting.keep,flat,eval.eq_8,Casting.calendar,field_now calendar,E.empty,eval.eq_1]
  exact date_fold lib snap env ds k read []

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}

theorem held_calendar (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root s) :
    s.now.lookup "calendar" = some (.many .seq dayT (d.ordered.map day)) := by
  have openGame := init.1
  unfold Flow.beginGame at openGame
  obtain ⟨_,parsed,_⟩ := SlotBridge.bindOK.mp openGame
  have same := CastWire.decoded_row dec ((Casting.legal_iff _ _).mp parsed).1
  have cf : "calendar" ∈ Casting.layout.map Prod.fst := by decide
  induction reach with
  | initial =>
    rw [Invariant.config_at_start init.1 parsed cf,same]
    rfl
  | extend _ edge ih =>
    rw [Invariant.write_locked (p := Round.program) (Invariant.no_config_write _ _ "calendar" cf) edge]
    exact ih

theorem actual_day (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (pos : n.node.point = 301) :
    ∃ k, s.now.lookup "day" = some (.n k) ∧ todayRows d.ordered k ≠ [] := by
  obtain ⟨frame,pc,mem,_⟩ := normalized_offer norm
  have full := (Invariant.reachable_layout init.1 reach).1
  obtain ⟨active,_⟩ := resolve_necessary Invariant.installed_verify full (normalized_at pc norm)
  have on := (List.mem_filter.mp (show n.node ∈ guards Round.program s frame from
    by rw [active]; simp)).2
  obtain ⟨test,eq⟩ := (at_301 mem pos).2.1
  rw [eq] at on
  have notEmpty := (yes_both on).1
  rw [actual_view mem] at notEmpty
  have dg : grant Round.program.schema 310 .now "day" = some .nat := by rfl
  have cg : grant Round.program.schema 310 .now "calendar" = some (seqT dayT) := by rfl
  obtain ⟨x,h,t⟩ := complete_reads full 310 .now _ _ dg
  obtain ⟨k,rfl⟩ := typed_nat t
  have cal := held_calendar init dec reach
  have dnow : (Source.view (snapshot s)).now.lookup "day" = some (.n k) := need_hit h
  have cnow : (Source.view (snapshot s)).now.lookup "calendar" = some (.many .seq dayT (d.ordered.map day)) := by
    rw [Source.view,restrict,visible_lookup cg]; exact cal
  have old := dnow
  rw [Source.view,restrict,visible_lookup dg] at old
  refine ⟨k,old,?_⟩
  intro missing
  rw [no,Stock.blankDay,Casting.empty,E.eq,E.size,E.n,eval.eq_4,eval.eq_5,eval.eq_4,
    atDate dnow cnow,missing,List.map_nil,eval.eq_1] at notEmpty
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,
    List.length_nil,beq_self_eq_true,Bool.not_true,yes,Bool.false_eq_true] at notEmpty

theorem FromStep.public_title (h : FromStep s n l ms env mid raw old post wire)
    (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (pos : n.node.point = 301) :
    ∃ k title, s.now.lookup "day" = some (.n k) ∧ Scheduled d k title ∧
      eval Round.program.library (restrict Round.program.schema n.node.point mid) env
        Event.publicName = .ok (.key "文本" title) := by
  obtain ⟨k,hit,ne⟩ := actual_day init dec reach norm pos
  have dg : grant Round.program.schema 310 .now "day" = some .nat := by rfl
  have cg : grant Round.program.schema 310 .now "calendar" = some (seqT dayT) := by rfl
  have dnow : (Source.view mid).now.lookup "day" = some (.n k) := by
    rw [Source.view,restrict,visible_lookup dg,h.frame (at_301 h.node pos).1,hit]
  have cal := held_calendar init dec reach
  have cnow : (Source.view mid).now.lookup "calendar" = some (.many .seq dayT (d.ordered.map day)) := by
    obtain ⟨_,_,put⟩ := h.before
    have fixed : allow Round.program.schema n.node.point "calendar" = none :=
      Invariant.no_config_write _ _ _ (by decide) _
    rw [Source.view,restrict,visible_lookup cg,(install_frame put).2.2 _ (.inr fixed)]
    exact cal
  obtain ⟨⟨dayNum,title,note,key,actor⟩,tail,eq⟩ := List.exists_cons_of_ne_nil ne
  have mem := List.mem_filter.mp (show (dayNum,title,note,key,actor) ∈ todayRows d.ordered k from
    by rw [eq];simp)
  have date : dayNum = k := beq_iff_eq.mp mem.2
  subst dayNum
  refine ⟨k,title,hit,⟨note,key,actor,Calendar.read_back mem.1⟩,?_⟩
  rw [actual_view h.node,Event.publicName,dayTitle,Event.today,Event.head,Casting.get,nth,E.n,
    E.first,E.second,eval.eq_4,eval.eq_4,eval.eq_5,eval.eq_5,atDate dnow cnow,eq,List.map_cons,eval.eq_1]
  simp only [Event.dayEmpty,Event.missing,Casting.event,txt,E.key,E.pair,E.n,eval.eq_1,eval.eq_5,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply]
  rfl

end Joint.ModuleSupport.Origin
