import Inverse.Observation
import Inverse.Layers

/-! 见 docs/inverse/history-rules/proof.md A。只比较本次判断的充分条件，
    不覆盖任一端的具体状态、制作、日志或未消费额度。 -/
namespace HistoryRules
open Inverse Rule Rule.Machine

abbrev Fields := List String

def compact (ks : Fields) : Fields := ks.foldr (fun k acc => acc.insert k) []

@[simp] theorem mem_compact {k : String} {ks : Fields} : k ∈ compact ks ↔ k ∈ ks := by
  induction ks with
  | nil => simp [compact]
  | cons x xs ih => simp only [compact, List.foldr_cons, List.mem_insert_iff, List.mem_cons] at *
                    rw [ih]

structure Related (a : Audience) (ks : Fields) (s t : State) : Prop where
  pc : s.pc = t.pc
  now : ∀ k ∈ ks, s.now.lookup k = t.now.lookup k
  past : ∀ k ∈ ks, s.log.map (fun e => e.after.lookup k) = t.log.map (fun e => e.after.lookup k)
  msgs : ∀ i ∈ a.seats, observe s i s.log.length = observe t i t.log.length

def testRelated (a : Audience) (ks : Fields) (s t : State) : Bool :=
  decide (s.pc = t.pc) &&
  (ks.all fun k => decide (s.now.lookup k = t.now.lookup k)) &&
  (a.seats.all fun i => decide (observe s i s.log.length = observe t i t.log.length)) &&
  (ks.all fun k => decide (s.log.map (fun e => e.after.lookup k) = t.log.map (fun e => e.after.lookup k)))

theorem testRelated_iff {a ks s t} : testRelated a ks s t = true ↔ Related a ks s t := by
  simp only [testRelated, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨pc, now⟩, msgs⟩, past⟩ => ⟨pc,now,past,msgs⟩,
    fun r => ⟨⟨⟨r.pc,r.now⟩,r.msgs⟩,r.past⟩⟩

theorem related_refl (a ks s) : Related a ks s s :=
  ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem related_mono {a small big s t} (sub : small ⊆ big) (r : Related a big s t) :
    Related a small s t :=
  ⟨r.pc,fun _ m => r.now _ (sub m),fun _ m => r.past _ (sub m),r.msgs⟩

theorem Related.symm {a ks s t} (r : Related a ks s t) : Related a ks t s :=
  ⟨r.pc.symm,fun k h => (r.now k h).symm,fun k h => (r.past k h).symm,
    fun i h => (r.msgs i h).symm⟩

end HistoryRules
