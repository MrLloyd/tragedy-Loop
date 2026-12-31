import Protagonist.ModuleIncidentFixed

/-! 从公告的同一次通过者表按实参下标提取人名，群众事件直接取当事版图。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

open Rule.Source Rule.Event Rule.Agree
variable {b : V} {gate : E} {dest : Exit} {vs : List V} {ix : Nat}

theorem From301.named_actor (f : From301 d root a e s)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (one : (Item.mk key actor).crowd = false)
    (index : ix < Track.Width (Source.view (snapshot s)).now) :
    ∃ name ∈ (Item.mk key actor).names, Real.host name ∈ g.names ∧
      ∀ (lib : Library) (env : Row), eval lib (Source.view (snapshot s)) env Event.slot = .ok (.n ix) →
        eval lib (Source.view (snapshot s)) env Event.actor = .ok (.key "卡" name) := by
  obtain ⟨xs,held,selected,size,_,_⟩ := f.people init dec line one
  have same : (Source.view (snapshot s)).now.lookup "eventTracks" = s.now.lookup "eventTracks" :=
    visible_lookup tracks_granted _
  have valid : ix < xs.length := by
    rw [←size,Track.Width,Invariant.items]
    rw [Track.Width,Invariant.items,same] at index; exact index
  obtain ⟨name,mem,eq⟩ := List.mem_map.mp (selected.subset (List.getElem_mem valid))
  refine ⟨name,mem,(actor_names dec init line one).2 _ mem,?_⟩
  intro lib env slot
  have seen : (Source.view (snapshot s)).now.lookup "eventActors" = s.now.lookup "eventActors" :=
    visible_lookup (by rfl) _
  have actors : eval lib (Source.view (snapshot s)) env Event.actors =
      .ok (.many .seq cardT xs) := field_now (seen.trans held)
  have absent : eval lib (Source.view (snapshot s)) env cardElse =
      .ok (.key "卡" "") := by rw [cardElse,Casting.card,E.key,eval.eq_1];rfl
  rw [Event.actor,index_exact actors slot absent,List.getElem?_eq_getElem valid,← eq];rfl

theorem From301.participant (f : From301 d root a e s)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (one : (Item.mk key actor).crowd = false)
    (index : ix < Track.Width (Source.view (snapshot s)).now) :
    ∃ name ∈ (Item.mk key actor).names, Real.host name ∈ g.names ∧
      eval (simpleLib key) (Source.view (snapshot s)) (Track.args ix) Event.actor =
        .ok (.key "卡" name) := by
  obtain ⟨name,mem,listed,read⟩ := f.named_actor init dec line one index
  exact ⟨name,mem,listed,read _ _ (by rw [Event.slot,Casting.v,eval.eq_2];rfl)⟩

theorem From301.crowd_zone (f : From301 d root a e x)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (group : (Item.mk key actor).crowd = true) (yes : e.announced = true) :
    actor ∈ boardNames ∧ x.now.lookup "actorZone" = some (.key "区域" actor) := by
  obtain ⟨s,u,n,l,ms,env,mid,raw,old,post,wire,h,_,keep⟩ := f.source init dec
  let snap := Source.view (snapshot s)
  have inside := (actor_domain dec line).2
  rw [if_pos group] at inside
  refine ⟨inside,?_⟩
  have actual := (h.item line).1
  obtain ⟨_,⟨_,_,_,actors,get⟩,_,whereAt,look⟩ := h.inputs
  obtain ⟨z,_,run⟩ := called_value at_actors actors
  have cleared := actual.collective actorLib [("区域",z)]
  rw [group] at cleared
  change eval actorLib snap [("区域",z)] (E.cond (Rule.Event.crowd Rule.Event.actual)
    Rule.Event.noItems _) = _ at run
  rw [Death.eval_cond cleared,if_pos rfl,Rule.Event.noItems,E.empty,eval.eq_1] at run
  cases run
  rw [keep.same "actorZone" (by decide),shared h "actorZone" (by decide),look]
  rcases Event.Bound.cond_result whereAt with atZone|nowhere
  · rw [actual.zone inside _ _] at atZone;cases atZone;rfl
  rw [Event.nowhere,area,E.key,eval.eq_1] at nowhere
  cases nowhere
  have impossible := V.b.inj (Except.ok.inj ((passed_exact get look _ _).symm.trans h.actual))
  rw [yes] at impossible
  contradiction

end Joint.ModuleSupport.Origin.Incident
