import Protagonist.ModuleEventPrepare
import Protagonist.ModuleOriginsActor

/-! 从同一合法日历行解码 G8 当事者与真实事件键。公开标题允许伪造，
    因而仅用于在原候选列中定位该行，不用于改动真实键。 -/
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

theorem actor_domain (dec : Decoded r g cap i d)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    key ∈ Make.events r.m e.code ∧
      actor ∈ (if (Item.mk key actor).crowd then boardNames else g.names) := by
  obtain ⟨today⟩ := on_date dec .blank (fun _ => "") (show Scheduled d e.date e.code from
    ⟨_,_,_,line⟩)
  have atDay := today.before
  have row : items (exactScope r g d) e.date e.code = [⟨key,actor⟩] := by
    simp [items,exactScope,fromAddress,line]
  rw [row,readItem,exact_day,decimal_index] at atDay
  have id : Item.mk key actor = today.t := Option.some.inj atDay
  have wide := today.after
  rw [← id,readItem] at wide
  simp only [Bind.bind,Option.bind_eq_some] at wide
  obtain ⟨_,_,pos⟩ := wide
  have valid : Item.mk key actor ∈ (Make.events r.m e.code).flatMap (fun k =>
      (if (Item.mk k "").crowd then Make.boards else g.names).map (Item.mk k)) :=
    List.mem_of_getElem? pos
  obtain ⟨k,ok,atEntry⟩ := List.mem_flatMap.mp valid
  obtain ⟨name,scope,eq⟩ := List.mem_map.mp atEntry
  injection eq with k_eq n_eq
  subst key actor
  exact ⟨ok,scope⟩

structure EventAt (snap : Snapshot) (item : Item) : Prop where
  actual : ∀ lib env, eval lib snap env Rule.Event.actual = .ok (.key "事件" item.key)
  named : ∀ lib env, eval lib snap env Rule.Event.named = .ok (.key "当事人" item.actor)

theorem Announcement.item (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    EventAt (Source.view (snapshot s)) ⟨key,actor⟩ ∧ EventAt (Source.view mid) ⟨key,actor⟩ := by
  constructor <;> constructor <;> intro lib env
  all_goals
    obtain ⟨left,right⟩ := h.today line lib env
    simp only [Rule.Event.actual,Rule.Event.named,dayEvent,dayActor,E.first,E.second,eval.eq_4,left,right]
    rfl

variable {snap : Snapshot} {item : Item}
theorem EventAt.collective (h : EventAt snap item) (lib : Library) (env : Row) :
    eval lib snap env (Rule.Event.crowd Rule.Event.actual) = .ok (.b item.crowd) := by
  let ks := ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"]
  have test : eval lib snap env (klist "事件" ks) =
      .ok (.many .seq eventT (ks.map (V.key "事件"))) := by rw [klist,eval.eq_1];rfl
  change eval lib snap env ((klist "事件" ks).has Rule.Event.actual) = _
  rw [E.has,Death.eval_at_bin _ test (h.actual _ _)]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp [Item.crowd,ks]

def actorPair (tag a : String) := (V.key "当事人" a,V.key tag a)

theorem same_actor {names : List String} {tag a : String} {y : V}
    (hit : (V.key "当事人" a,y) ∈ names.map (actorPair tag)) : y = V.key tag a := by
  obtain ⟨x,_,eq⟩ := List.mem_map.mp hit
  cases eq
  rfl

theorem EventAt.zone (h : EventAt snap item) (inside : item.actor ∈ boardNames)
    (lib : Library) (env : Row) :
    eval lib snap env Rule.Event.byZone = .ok (.key "区域" item.actor) := by
  have rows : eval lib snap env (.lit Constants.actorAreas) = .ok (.many .seq Constants.actorAreaT
      ((boardNames.map (actorPair "区域")).map encodeRow)) := by rw [eval.eq_1];rfl
  have fb : eval lib snap env Rule.Event.nowhere = .ok (.key "区域" "候场") := by
    rw [Rule.Event.nowhere,area,E.key,eval.eq_1];rfl
  exact lookup_selected rows fb (by decide) (h.named lib env) (by decide)
    (.inl (List.mem_map_of_mem inside)) (fun _ m => same_actor m)

theorem EventAt.card (h : EventAt snap item) (inside : item.actor ∈ characterNames)
    (lib : Library) (env : Row) :
    eval lib snap env Rule.Event.byCard = .ok (.key "卡" item.actor) := by
  have rows : eval lib snap env (.lit Constants.actorCards) = .ok (.many .seq Constants.actorCardT
      ((characterNames.map (actorPair "卡")).map encodeRow)) := by rw [eval.eq_1];rfl
  have fb : eval lib snap env Rule.Event.cardElse = .ok (.key "卡" "") := by
    rw [Rule.Event.cardElse,Casting.card,E.key,eval.eq_1];rfl
  exact lookup_selected rows fb (by decide) (h.named lib env) (by decide)
    (.inl (List.mem_map_of_mem inside)) (fun _ m => same_actor m)

end Joint.ModuleSupport.Origin
