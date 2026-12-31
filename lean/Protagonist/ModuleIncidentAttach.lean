import Protagonist.ModuleIncidentActor

/-! 附着列值来自同段实参的当事者或实际群众版图。未落入任何有效行的补空结果不产生附着。 -/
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

open Rule.Event Rule.Source Rule.Agree
variable {b : V} {gate : E} {dest : Exit} {vs : List V} {names : List String}

def AttachAt (names : List String) (x : V) :=
  ∃ ys, Track.Column x 5 (.many .seq placeT ys) ∧
    ∀ y ∈ ys, ∃ name ∈ names, y = .key "位置" name ∧ name ≠ "库存"

theorem attach_nil {p : Impact} (empty : p.attachments = .empty .seq placeT)
    (read : eval lib snap env p.data = .ok b) : AttachAt names b := by
  unfold Impact.data at read
  rw [empty] at read
  refine ⟨[],Track.column_of (e:=.empty .seq placeT) read rfl (by rw [E.empty,eval.eq_1];rfl),?_⟩
  simp

theorem attach_item {p : Impact} {name : String} {arg : E}
    (tag : p.attachments = Event.one arg) (read : eval lib snap env p.data = .ok b)
    (hit : name ∈ names) (other : name ≠ "库存")
    (val : eval lib snap env arg = .ok (.key "位置" name)) : AttachAt names b := by
  unfold Impact.data at read
  rw [tag] at read
  have yes : eval lib snap env (Event.one arg) =
      .ok (.many .seq placeT [.key "位置" name]) := by
    rw [Event.one,E.one,Death.eval_at_un _ val];rfl
  refine ⟨[_],Track.column_of read rfl yes,?_⟩
  intro y m
  exact ⟨_,hit,List.mem_singleton.mp m,other⟩

def Attaches (d : Digits) (e : Section) (names : List String) :=
  ∃ note key actor, d.ordered.lookup e.date = some (e.code,note,key,actor) ∧
    ((key = "HSA.E9" ∧ names = [actor]) ∨
     (key ∈ ["MZ.E2","MC.E2","HSA.E8"] ∧ names = (Item.mk key actor).names))

theorem same_targets (before : Track.Before root s t n l env gate dest)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (f : From301 d root a e s) (yes : e.announced = true)
    (allow : Attaches d e names) :
    ∃ vs, t.now.lookup "eventBatch" = some (.many .seq impactT vs) ∧
      ∀ b ∈ vs, AttachAt names b := by
  obtain ⟨note,key,actor,line,host⟩ := allow
  have member : key ∈ simpleKeys := by
    rcases host with ⟨rfl,_⟩|⟨k,_⟩
    · decide
    simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl <;> decide
  obtain ⟨_,_,chosen,rows⟩ := simple_batch before init dec f (key:=key)
    ⟨member,.inr ⟨_,_,line⟩⟩
  refine ⟨_,chosen.saved,?_⟩
  intro b m
  rcases rows b m with ⟨_,_,_,read⟩|⟨_,ix,index,read⟩
  · exact attach_nil (p:={}) rfl read
  rcases host with ⟨rfl,rfl⟩|⟨k,rfl⟩
  · obtain ⟨board,zone⟩ := f.crowd_zone init dec line rfl yes
    have no : ∀ x ∈ boardNames, x ≠ "库存" := by decide
    have active : eval (simpleLib "HSA.E9") (Source.view (snapshot s)) (Track.args ix)
        Event.actorZone = .ok (.key "区域" actor) := by
      apply field_now
      exact (visible_lookup (by rfl) _).trans zone
    exact attach_item (p:=simpleEffect "HSA.E9") (arg:=fromArea actorZone) rfl read
      List.mem_cons_self (no _ board) (Ledger.area_value (by decide) active board)
  have card : (Item.mk key actor).crowd = false ∧
      (simpleEffect key).attachments = Event.one (fromCard Event.actor) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  obtain ⟨name,good,host,val⟩ := f.participant init dec line card.1 index
  have listed := Real.listed dec init host
  have no : ∀ x ∈ characterNames, x ≠ "库存" := by decide
  exact attach_item card.2 read good (no _ listed) (Ledger.card_value (by decide) val listed)

theorem zero_targets (before : Track.Before root s t n l env gate dest)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (f : From301 d root a e s) (k : Keyed d e key)
    (none : (simpleEffect key).attachments = .empty .seq placeT) :
    ∃ vs, t.now.lookup "eventBatch" = some (.many .seq impactT vs) ∧
      ∀ b ∈ vs, AttachAt [] b := by
  obtain ⟨_,_,chosen,rows⟩ := simple_batch before init dec f k
  refine ⟨_,chosen.saved,?_⟩
  intro b hit
  rcases rows b hit with ⟨_,_,_,read⟩|⟨_,_,_,read⟩
  · exact attach_nil (p:={}) rfl read
  exact attach_nil none read

end Joint.ModuleSupport.Origin.Incident
