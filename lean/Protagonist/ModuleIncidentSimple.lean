import Protagonist.ModuleIncidentSolo
import Protagonist.ModuleEventAreaKey

/-! 从 310 原分量回到实参求值。适用于不调用子事件、无事件参数选择的七个键，以及黑猫的空段。 -/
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
variable {b : V} {gate : E} {dest : Exit}

def simpleKeys := ["","MZ.E3","MC.E6","MC.E11","MZ.E2","MC.E2","HSA.E8","HSA.E9"]

def simpleName (k : String) :=
  match k with
  | "MZ.E3" => "G8.伪造事件/1"
  | "MC.E6" => "G8.封锁/1"
  | "MC.E11" => "G8.银色子弹/1"
  | "HSA.E8" => "G8.言灵诅咒/1"
  | "HSA.E9" => "G8.诅咒活化/1"
  | _ => "G8.伪装自杀/1"

def fakeCheck := both (boards.has (Dusk.origin Event.actor))
  (le (.n 2) (Event.areaPlot (Dusk.origin Event.actor)))
def blockCheck := both (no called) (boards.has zoneNow)
def blockMessages := E.cond blockCheck (Death.announce "封锁" (Deal.fields [text zoneNow])) noMessages

def simpleEffect (k : String) : Impact :=
  match k with
  | "" => {}
  | "MZ.E3" => {deaths := whenLoss fakeCheck}
  | "MC.E6" => {blocked := .cond blockCheck (one zoneNow) noAreas, messages := blockMessages}
  | "MC.E11" => {evening := .b true}
  | "HSA.E8" => {attachments := one (fromCard Event.actor)}
  | "HSA.E9" => {attachments := one (fromArea actorZone)}
  | _ => {attachments := one (fromCard Event.actor),forbid := .b true}

def simpleLib (k : String) := suffix stageLib (simpleName k)
def Simple (snap : Snapshot) (k : String) (b : V) :=
  (∃ lib snap env, eval lib snap env (Impact.data {}) = .ok b) ∨
    (k ≠ "" ∧ ∃ i, i < Track.Width snap.now ∧
      eval (simpleLib k) snap (Track.args i) (simpleEffect k).data = .ok b)

theorem simple_empty : Track.EmptyOK (Simple snap key) := by
  intro lib view env result read
  rintro part used meta val rfl
  have ok := Rule.Friendly.Evidence.Gift.one_value read used
  obtain ⟨_,_,_,data,eq⟩ := Event.Routes.pair_run ok
  cases eq; exact .inl ⟨_,_,_,data⟩

def simpleBindings (b : Event.Recipe) := b.keys.all fun k =>
  k != "" && (!simpleKeys.contains k || b.formulae.all fun f =>
    f.key == simpleName k && match f.body with
      | .bind _ e _ => sameE e (Event.fixed (simpleEffect k))
      | _ => false)

theorem simple_table : Event.recipes.all simpleBindings = true := by decide +kernel

theorem simple_accept (member : key ∈ simpleKeys) (snap : Snapshot) :
    Track.Accepted (Solo key) snap (Simple snap key) := by
  intro b inside k mem allowed f part tail body i index link eq result run
  have cert := List.all_eq_true.mp (List.all_eq_true.mp simple_table _ inside) _ mem
  obtain ⟨nonempty,table⟩ := Bool.and_eq_true_iff.mp cert
  have ne := bne_iff_ne.mp nonempty
  cases allowed.resolve_left ne
  rw [List.contains_iff_mem.mpr member,Bool.not_true,Bool.false_or] at table
  obtain ⟨code,formula⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp table _ part)
  rw [eq] at formula
  have same : simpleLib key = tail := by rw [simpleLib,suffix,←beq_iff_eq.mp code,link];rfl
  rw [sameE_eq formula] at run
  rintro choice used meta val rfl
  have ok := Rule.Friendly.Evidence.Gift.one_value run used
  obtain ⟨_,_,_,data,eq⟩ := Event.Routes.pair_run ok
  cases eq; exact .inr ⟨ne,i,index,same.symm ▸ data⟩

def Keyed (d : Digits) (e : Section) (k : String) :=
  k ∈ simpleKeys ∧
    ((k = "" ∧ ∃ note key, d.ordered.lookup e.date = some (e.code,note,key,"黑猫")) ∨
      ∃ note actor, d.ordered.lookup e.date = some (e.code,note,k,actor))

theorem simple_batch (before : Track.Before root s t n l env gate dest)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (f : From301 d root a e s) (k : Keyed d e key) :
    ∃ mid vs, Batched s t n (env ++ n.env) mid vs ∧ ∀ b ∈ vs, Simple (Source.view (snapshot s)) key b := by
  have yes := k.1
  have valid : ∀ x ∈ simpleKeys, x ∉ Event.callSources ∧ "HSA.E4" ≠ x := by decide +kernel
  obtain ⟨none,outside⟩ := valid key yes
  have stored : Track.Stored (Solo key) s.now := by
    rcases k.2 with ⟨rfl,_,_,line⟩|⟨_,_,line⟩
    · exact f.black init dec line (solo_closed none) (.inl rfl)
    exact f.one init dec line none
  exact batch before init stored (.inl rfl)
    (fun h => outside (h.resolve_left (by decide))) simple_empty (simple_accept yes _)

end Joint.ModuleSupport.Origin.Incident
