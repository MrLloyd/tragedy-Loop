import Protagonist.ModuleEventAdvance

/-! 301 使用隐藏日历键。303 从本模组目录按标题调用，没有匹配时
    只能取得空键。两者均不能凭同名标题挪用其他配置的效果。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event Rule.Event.Evidence SlotRelation CastStage Real
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {m k : String} {P : String → Prop}

theorem called (mode : snap.now.lookup "m" = some (.key "模组" m))
    (arg : eval Round.program.library snap env calledKey = .ok out) :
    ∃ k, out = codeV k ∧ Local m k := by
  let rows := collect "公开名表" incidents (.pair Casting.textT eventT)
    ((incidentTitle (v "公开名表")).pair (incidentId (v "公开名表")))
  let row := fun (i : Incident) => V.pair (.key "文本" i.2.2) (codeV i.2.1)
  have link : incidentLink Round.program.library := ⟨_,_,rfl,rfl,rfl⟩
  have names : eval Round.program.library snap env rows =
      .ok (.many .seq (.pair Casting.textT eventT) ((directory m).map row)) := by
    refine collect_eval (read_directory link mode env) ?_
    intro x _ prev
    simp only [incidentId,incidentTitle,E.first,E.second,E.pair,v,eval.eq_4,eval.eq_5,eval.eq_2]
    rfl
  refine Ledger.Power.lookup_safe (src:=rows) (fun value => ∃ k, value = codeV k ∧ Local m k)
    ?_ ?_ (by decide) arg
  · intro table read title result hit
    cases Except.ok.inj (read.symm.trans names)
    obtain ⟨i,mem,eq⟩ := List.mem_map.mp (has_many.mp hit)
    cases eq
    exact ⟨_,rfl,.inr (List.mem_map_of_mem mem)⟩
  · intro result run
    rw [missing,event,E.key,eval.eq_1] at run
    cases run
    exact ⟨_,rfl,.inl rfl⟩

theorem scheduled (dec : Decoded r g cap i d) {date title note actor}
    (line : d.ordered.lookup date = some (title,note,k,actor)) : Local r.m k := by
  obtain ⟨today⟩ := on_date dec .blank (fun _ => "") (show Scheduled d date title from
    ⟨_,_,_,line⟩)
  have atDay := today.before
  have row : items (exactScope r g d) date title = [⟨k,actor⟩] := by
    simp [items,exactScope,fromAddress,line]
  rw [row,readItem,exact_day,decimal_index] at atDay
  have id : Item.mk k actor = today.t := Option.some.inj atDay
  have wide := today.after
  rw [← id,readItem] at wide
  simp only [Bind.bind,Option.bind_eq_some] at wide
  obtain ⟨_,_,pos⟩ := wide
  have valid : Item.mk k actor ∈ (Make.events r.m title).flatMap (fun code =>
      (if (Item.mk code "").crowd then Make.boards else g.names).map (Item.mk code)) :=
    List.mem_of_getElem? pos
  obtain ⟨code,ok,atEntry⟩ := List.mem_flatMap.mp valid
  obtain ⟨name,_,eq⟩ := List.mem_map.mp atEntry
  injection eq with k_eq _
  subst code
  obtain ⟨item,mem,eq⟩ := List.mem_map.mp (event_title (actor:=actor) ok)
  exact .inr (List.mem_map.mpr ⟨_,mem,(V.key.inj (Prod.mk.inj eq).1).2⟩)

theorem actual (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (pos : n.node.point = 301)
    (same : mid.now.lookup "day" = s.now.lookup "day")
    (cal : mid.now.lookup "calendar" = s.now.lookup "calendar") (env : Row) :
    ∃ key, Local r.m key ∧ eval Round.program.library (Source.view mid) env Event.actual =
      .ok (.key "事件" key) := by
  obtain ⟨date,hit,ne⟩ := actual_day init dec reach norm pos
  obtain ⟨⟨num,title,note,key,actor⟩,tail,eq⟩ := List.exists_cons_of_ne_nil ne
  have mem := List.mem_filter.mp (show (num,title,note,key,actor) ∈ todayRows d.ordered date from
    by rw [eq];simp)
  have matchDay : num = date := beq_iff_eq.mp mem.2
  subst num
  have line : d.ordered.lookup date = some (title,note,key,actor) := Calendar.read_back mem.1
  have dg : grant Round.program.schema 310 .now "day" = some .nat := by rfl
  have cg : grant Round.program.schema 310 .now "calendar" = some (seqT dayT) := by rfl
  have dnow : (Source.view mid).now.lookup "day" = some (.n date) :=
    (visible_lookup dg _).trans (same.trans hit)
  have cnow : (Source.view mid).now.lookup "calendar" = some (.many .seq dayT (d.ordered.map day)) :=
    (visible_lookup cg _).trans (cal.trans (held_calendar init dec reach))
  refine ⟨_,scheduled dec line,?_⟩
  simp only [Event.actual,dayEvent,E.first,E.second,eval.eq_4,exact_today dnow cnow line];rfl

end Joint.ModuleSupport.Origin.Track
