import Protagonist.ModuleIncidentSimple
import Protagonist.ModuleIncidentRequests
import Protagonist.ModuleIncidentSeries
import Protagonist.ModuleEventBatchPoint

/-! 直接段和黑猫不涉及移动、实物增减。唯一可能的额外死亡请求是伪造事件的空目标。 -/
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
variable {b : V} {gate : E} {dest : Exit} {vs : List V}

def onlyNull (e : E) (path : List Way) := path.isEmpty && sameE e (.lit (.null cardT))
def harmless (b : V) := InPath (· = V.null cardT) requestPath b

structure Static (x : V) : Prop where
  add : Track.Column x 0 (.many .seq countT [])
  remove : Track.Column x 1 (.many .seq countT [])
  move : Track.Column x 2 (.many .seq locT [])
  requests : harmless x

def plainRow (q : Impact) := sameE q.adds Stock.noCounts && sameE q.removes Stock.noCounts &&
  sameE q.moves Event.noLoc && Rule.Source.inspect onlyNull q.data requestPath

theorem simple_plain : simpleKeys.all (fun k => plainRow (simpleEffect k)) = true := by decide +kernel

theorem plain_effect {q : Impact} (shape : plainRow q = true)
    (run : eval lib snap env q.data = .ok b) : Static b := by
  simp only [plainRow,Bool.and_eq_true] at shape
  obtain ⟨⟨⟨add,remove⟩,move⟩,req⟩ := shape
  have valid : harmless b := by
    apply inspect_ok (valid := fun _ => True) _ _ req trivial run
    · intros;trivial
    intro env _ arg path ok value read
    simp only [onlyNull,Bool.and_eq_true,List.isEmpty_iff] at ok
    rw [ok.1]
    rw [sameE_eq ok.2,eval.eq_1] at read;cases read;rfl
  unfold Impact.data at run
  rw [sameE_eq add,sameE_eq remove,sameE_eq move] at run
  exact ⟨Track.column_of (e:=Stock.noCounts) run rfl (by rw [Stock.noCounts,E.empty,eval.eq_1];rfl),
    Track.column_of (e:=Stock.noCounts) run rfl (by rw [Stock.noCounts,E.empty,eval.eq_1];rfl),
    Track.column_of (e:=Event.noLoc) run rfl (by rw [Event.noLoc,E.empty,eval.eq_1];rfl),valid⟩

theorem Simple.static (ok : Simple snap key b) (member : key ∈ simpleKeys) : Static b := by
  rcases ok with ⟨_,_,_,read⟩|⟨_,_,_,read⟩
  · exact plain_effect (q:={}) (by decide +kernel) read
  exact plain_effect (List.all_eq_true.mp simple_plain _ member) read

theorem no_targets (before : Track.Before root s t n l env gate dest)
    (init : Start q (d.json z g) root)
    (saved : t.now.lookup "eventBatch" = some (.many .seq impactT vs))
    (rows : ∀ b ∈ vs, harmless b) :
    ∃ bag, t.now.lookup "deathRequests" = some bag ∧ Track.NoPerson bag := by
  obtain ⟨_,_,read,saved',bag,run,get⟩ := loads before
  rw [saved] at saved';cases saved'
  have ok := requests_of (P:=(· = V.null cardT)) (ds:=[.right]) (fun v found => by
    cases Except.ok.inj (read.symm.trans found)
    rintro b ⟨_,_,_,eq,m⟩
    cases eq; exact rows _ m) run
  obtain ⟨_,lookup,typed⟩ := (Invariant.reachable_layout init.1 (.extend before.prev before.actual.raw)).1.1
    "deathRequests" _ rfl
  change t.now.lookup "deathRequests" = _ at lookup
  rw [get] at lookup;cases lookup
  obtain ⟨_,rfl,each⟩ := typed_many typed
  obtain ⟨xs,rfl⟩ := Track.request_list each
  refine ⟨_,get,xs,rfl,fun v => List.count_eq_zero_of_not_mem ?_⟩
  intro hit
  obtain ⟨⟨i,a⟩,m,eq⟩ := List.mem_map.mp hit
  cases eq
  have bad : V.just v = V.null cardT :=
    ok _ ⟨_,_,_,rfl,List.mem_map_of_mem (f:=Death.rowOf) m⟩ _ _ rfl
  contradiction

structure StaticState (r : Row) : Prop where
  adds : r.lookup "adds" = some (.many .seq countT [])
  removes : r.lookup "removes" = some (.many .seq countT [])
  moves : r.lookup "moves" = some (.many .seq locT [])
  noTargets : ∃ bag, r.lookup "deathRequests" = some bag ∧ Track.NoPerson bag

theorem simple_state (before : Track.Before root s t n l env gate dest)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (f : From301 d root a e s) (k : Keyed d e key) : StaticState t.now := by
  obtain ⟨mid,vs,bat,rows⟩ := simple_batch before init dec f k
  obtain ⟨j,hi,id⟩ := before.key
  have patch := (choice_data before.actual.mem id hi).2.1
  have plain := fun b m => (rows b m).static k.1
  refine ⟨?_,?_,?_,no_targets before init bat.saved (fun _ m => (plain _ m).requests)⟩
  · exact bat.lookup before (by rw [patch];exact List.mem_iff_getElem?.mpr ⟨6,rfl⟩)
      (Track.empty_column bat.selected (fun _ m => (plain _ m).add))
  · exact bat.lookup before (by rw [patch];exact List.mem_iff_getElem?.mpr ⟨7,rfl⟩)
      (Track.empty_column bat.selected (fun _ m => (plain _ m).remove))
  exact bat.lookup before (by rw [patch];exact List.mem_iff_getElem?.mpr ⟨8,rfl⟩)
    (Track.empty_column bat.selected (fun _ m => (plain _ m).move))

end Joint.ModuleSupport.Origin.Incident
