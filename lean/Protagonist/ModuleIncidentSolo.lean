import Protagonist.ModuleIncidentBatch
import Protagonist.ModuleIncidentPredict

/-! 黑猫的正式七段只有空计划，即使真实日历键属于可嵌套调用的事件。 -/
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

open Rule.Event Rule.Agree Rule.Source
variable {P : String → Prop} {out : V}

theorem empty_cat (card : eval lib snap env Event.byCard = .ok (.key "卡" "黑猫"))
    (read : eval lib snap env Event.directPlan = .ok out) :
    out = Event.planV [("",0)] := by
  have black : eval lib snap env Event.cat = .ok (.b true) :=
    by
      change eval lib snap env (Event.byCard.eq (Casting.card "黑猫")) = .ok (.b ("黑猫" == "黑猫"))
      exact cmp card (by rw [Casting.card,E.key,eval.eq_1];rfl)
  rw [Event.directPlan,Death.eval_cond black,if_pos rfl] at read
  simp only [Event.one,E.one,E.pair,missing,Casting.event,E.key,E.n,eval] at read
  cases read;rfl

theorem cat_rows (card : eval lib snap env Event.byCard = .ok (.key "卡" "黑猫"))
    (run : eval lib snap env (repeatFor directPlan) = .ok out) (absent : P "") :
    Track.OnRows P out := by
  have none : Track.OnPlan P [("",0)] := fun _ hit => by
    cases List.mem_singleton.mp hit;exact absent
  rcases Bound.cond_result run with board|cards
  · obtain ⟨_,h,rfl⟩ := Bound.one_result board
    cases empty_cat card h
    exact ⟨_,rfl,fun v m => ⟨_,List.mem_singleton.mp m,none⟩⟩
  · obtain ⟨n,_,_,h,result⟩ := Bound.bin_result cards
    cases empty_cat card h
    cases n <;> try contradiction
    cases result
    exact ⟨_,rfl,fun v m => ⟨_,(List.mem_replicate.mp m).2,none⟩⟩

theorem From301.black (f : From301 d root a e x)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (line : d.ordered.lookup e.date = some (e.code,note,key,"黑猫"))
    (closed : Track.Closed P) (absent : P "") : Track.Stored P x.now := by
  have single : (Item.mk key "黑猫").crowd = false := by
    cases eq : (Item.mk key "黑猫").crowd
    · rfl
    have name := (actor_domain dec line).2
    rw [if_pos eq] at name
    exact False.elim ((by decide : "黑猫" ∉ boardNames) name)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h,_,keep⟩ := f.source init dec
  obtain ⟨xs,computed,read⟩ := Incident.tracks h
  have card := (h.item line).2.card (actor_names dec init line single).1
  exact (keep.tracks closed ⟨_,read,cat_rows (card _ _) computed absent⟩).1

def Solo (key x : String) := x = "" ∨ x = key

theorem solo_closed (none : key ∉ Event.callSources) : Track.Closed (Solo key) := by
  intro j k m good
  have inside : j ∈ Event.callSources := List.mem_map.mpr ⟨_,m,rfl⟩
  rcases good with rfl|rfl
  · exact False.elim ((by decide : "" ∉ Event.callSources) inside)
  exact False.elim (none inside)

theorem From301.one (f : From301 d root a e x)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (none : key ∉ Event.callSources) : Track.Stored (Solo key) x.now :=
  f.stored init dec line (solo_closed none) (.inl rfl) (.inr rfl)

end Joint.ModuleSupport.Origin.Incident
