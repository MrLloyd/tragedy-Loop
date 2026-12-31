import Protagonist.ModuleEventCandidates

/-! 真键查名使用 F1.事件，逐行核对 G8 段表中的标题。MZ.E3 在此处
    仍按真实效果标题计分，公开题只供日历域反查。 -/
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

abbrev Incident := String × String × String

def incidentRows : List Incident :=
  (Make.table Constants.incidents).filterMap fun
    | .pair (.key _ m) (.pair (.key _ k) (.key _ title)) => some (m,k,title)
    | _ => none

def incidentRow (i : Incident) :=
  V.pair (.key "模组" i.1) (.pair (.key "事件" i.2.1) (.key "文本" i.2.2))

def incidentEntry (i : Incident) := (V.key "事件" i.2.1,V.key "文本" i.2.2)

def directory (m : String) := incidentRows.filter (·.1 == m)

theorem incident_contents :
    Constants.incidents = .many .seq Constants.incidentT (incidentRows.map incidentRow) := rfl

theorem same_titles : incidentRows.all (fun i => (Item.mk i.2.1 "").actual == i.2.2) = true :=
  by decide +kernel

theorem event_title {m code key actor}
    (event : key ∈ Make.events m code) :
    (V.key "事件" key,V.key "文本" (Item.mk key actor).actual) ∈
      (directory m).map incidentEntry := by
  unfold Make.events at event
  rw [incident_contents] at event
  obtain ⟨v,inside,hit⟩ := List.mem_filterMap.mp event
  obtain ⟨⟨r,k,title⟩,mem,rfl⟩ := List.mem_map.mp inside
  simp only [incidentRow] at hit
  split at hit
  · rename_i ok
    cases hit
    have mode := (Bool.and_eq_true_iff.mp ok).1
    have name : (Item.mk key actor).actual = title := beq_iff_eq.mp (List.all_eq_true.mp same_titles _ mem)
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,mode⟩,by rw [name];rfl⟩
  · contradiction

theorem title_function {m key actor x}
    (entry : (V.key "事件" key,x) ∈ (directory m).map incidentEntry) :
    x = V.key "文本" (Item.mk key actor).actual := by
  obtain ⟨⟨r,k,title⟩,mem,eq⟩ := List.mem_map.mp entry
  have known : (Item.mk k actor).actual = title :=
    beq_iff_eq.mp (List.all_eq_true.mp same_titles _ (List.mem_filter.mp mem).1)
  cases eq
  rw [known]

def incidentLink (lib : Library) :=
  Linked lib "F1.事件" "_单位" (inScope Constants.incidents Constants.incidentT)

theorem linked_incidents : incidentLink eligibleLib := ⟨_,_,rfl,rfl,rfl⟩

variable {lib : Library} {snap : Snapshot} {m code : String} {item : Item}
theorem read_directory (link : incidentLink lib)
    (mode : snap.now.lookup "m" = some (.key "模组" m)) (env : Row) :
    eval lib snap env incidents =
      .ok (.many .seq Constants.incidentT ((directory m).map incidentRow)) := by
  rw [incidents,Progress.unit_call link,inScope,incident_contents]
  refine keep_eval (by decide) (by rw [eval.eq_1];rfl) ?_ (by intros;rfl)
  intro x _ vs
  rw [iter,E.eq,eval.eq_5,E.first,eval.eq_4,v,eval.eq_2,field_now mode]
  change Except.ok (V.b ((V.key "模组" x.1) == .key "模组" m)) = _
  rw [Death.key_test]

theorem EventAt.title (h : EventAt snap item) (link : incidentLink lib)
    (mode : snap.now.lookup "m" = some (.key "模组" m))
    (eventKey : item.key ∈ Make.events m code) (env : Row) :
    eval lib snap env (Rule.Event.findTitle Rule.Event.actual) = .ok (.key "文本" item.actual) := by
  let rows := collect "事件表" incidents (.pair eventT Casting.textT)
    ((incidentId (v "事件表")).pair (incidentTitle (v "事件表")))
  have names : eval lib snap env rows = .ok (.many .seq (.pair eventT Casting.textT)
      (((directory m).map incidentEntry).map encodeRow)) := by
    rw [List.map_map]
    refine collect_eval (read_directory link mode env) ?_
    intro x _ prev
    simp only [incidentId,incidentTitle,E.first,E.second,E.pair,v,eval.eq_4,eval.eq_5,eval.eq_2]
    rfl
  have fb : eval lib snap env (txt "") = .ok (.key "文本" "") := by rw [txt,E.key,eval.eq_1];rfl
  exact lookup_selected names fb (by decide +kernel) (h.actual _ _) (by decide)
    (.inl (event_title (actor:=item.actor) eventKey)) (fun _ hit => title_function (actor:=item.actor) hit)

end Joint.ModuleSupport.Origin
