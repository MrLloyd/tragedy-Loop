import Protagonist.ModuleEventSelected
import Protagonist.ModulePlacedImpactMessages

/-! 逐项审查 93 个真实事件的效果列。任何非空身份揭示来自自白的
    同一段、同一位当事人。隔离、空域与其他段均逐表达式排除。 -/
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

open Rule.Source Rule.Progress Rule.Space

variable {φ : V → Prop} {expr : E} {rs : List Recipe} {f : Formula}

open Delta.KeyImpact

variable {p : Actor} {part : V}

def uncover (x : V) (p : Actor) :=
  ∃ a b c d y f, x = .pair a (.pair b (.pair c (.pair d (.pair y f)))) ∧ Has (exposure p) y

def quiet (e : E) (ds : List Way) :=
  ds.isEmpty && Rule.Source.inspect slotTag e revealSlot

def declared (b : Recipe) := b.formulae.all fun f => match f.body with
  | .bind _ raw _ => Rule.Source.inspect quiet raw rowPath ||
    (sameE raw Event.confess && f.key == "G8.自白/1" && b.keys.all (fun k => k == "MZ.E9" || k == "LL.E8"))
  | _ => false

theorem declared_all : recipes.all declared = true := by decide +kernel

def Confessor (k : String) := k = "MZ.E9" ∨ k = "LL.E8"

def confessionLib := suffix stageLib "G8.自白/1"

def Said (P : String → Prop) (snap : Snapshot) (x : V) : Prop :=
  ∀ p, uncover x p → ∃ k, P k ∧ Confessor k ∧
    ∃ i result meta, i < (Invariant.items snap.now "eventTracks").length ∧
      eval confessionLib snap (args i) Event.confess = .ok result ∧ Has (.pair meta x) result

theorem by_quiet {ds : List Way} {other : Snapshot} (tag : Rule.Source.inspect quiet expr ds = true)
    (read : eval lib snap env expr = .ok out) : InPath (Said P other) ds out := by
  apply inspect_ok (valid := fun _ => True) _ _ tag trivial read
  · intros;trivial
  · intro env _ e path good val run
    simp only [quiet,Bool.and_eq_true,List.isEmpty_iff] at good
    rw [good.1]
    have no := no_exposure good.2 run
    intro p hit
    obtain ⟨a,b,c,d,y,f,rfl,_,_,_,eq,member⟩ := hit
    have none := no _ _ rfl _ _ rfl _ _ rfl _ _ rfl _ _ rfl
    rw [eq] at none;cases none;contradiction

theorem silent (P : String → Prop) (snap : Snapshot) : EmptyOK (Said P snap) := by
  intro lib s env value read
  have valid : Rule.Source.inspect quiet Event.skip rowPath = true := by decide +kernel
  exact by_quiet valid read

theorem isolated (P : String → Prop) (snap : Snapshot) : IsolationOK snap (Said P snap) := by
  intro env out run
  exact by_quiet (by decide +kernel) run

theorem accepts (P : String → Prop) (snap : Snapshot) : Accepted P snap (Said P snap) := by
  intro b inside k mem allowed f part tail body i indexOk link eq result run
  have cert := List.all_eq_true.mp (List.all_eq_true.mp declared_all _ inside) _ part
  rw [eq] at cert
  simp only [Rule.Joint.optionalEmpty,Bool.or_eq_true,Bool.and_eq_true] at cert
  rcases cert with q|⟨⟨confess,code⟩,keys⟩
  · exact by_quiet q run
  rw [sameE_eq confess] at run
  have source := List.all_eq_true.mp keys k mem
  simp only [Bool.or_eq_true,beq_iff_eq] at source
  rintro part used meta x rfl p _
  have same : confessionLib = tail := by
    rw [confessionLib,suffix,←beq_iff_eq.mp code,link]; rfl
  exact ⟨k,allowed,source,i,result,meta,indexOk,same.symm ▸ run,used⟩

end Joint.ModuleSupport.Origin.Track
