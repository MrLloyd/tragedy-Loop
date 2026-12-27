import Rules.FriendlyGiftBound
import Rules.FriendlyMeterActual
import Rules.FriendlyGiftSibling
import Rules.ProgressStill

namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Casting Round
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

noncomputable def sample (s : State) : Sample := by
  classical
  exact if h : ∃ a, Real (atPoint s 200) a then Classical.choose h
    else ⟨[],.b false,.b false,[],fun _ => ⟨false,⟨false,⟨0,.b false⟩⟩,[]⟩⟩

theorem real_sample {s} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) : Real (atPoint s 200) (sample s) := by
  have node : slot 0 ∈ program.nodes := by
    have eq : named "六友好" = [slot 0] := by rfl
    have hit : slot 0 ∈ named "六友好" := by rw [eq]; exact List.mem_singleton.mpr rfl
    exact (List.mem_filter.mp hit).1
  obtain ⟨_,check⟩ := verify_checked verified node
  have ok := sample_exists (complete_reads full 200) check.library
  unfold sample
  split
  · rename_i h
    exact Classical.choose_spec h
  · rename_i impossible
    exact False.elim (impossible ok)

theorem actual_filter {s n} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) (norm : normalize program s = .ok (some n))
    (pt : n.node.point = 200) :
    n.dom = singles (sample s).raw ∧
    effective program s policy = .ok (some (replace n (sample s).rowsKept)) := by
  obtain ⟨a,other,orig,on⟩ := actual_six verified full norm pt
  rw [here,pt] at other
  obtain ⟨raw,cooked⟩ := other.values
  obtain ⟨raw',cooked'⟩ := (real_sample verified full).values
  have eq1 : a.raw = (sample s).raw := (V.many.inj (Except.ok.inj (raw.symm.trans raw'))).2.2
  have eq2 : a.rowsKept = (sample s).rowsKept :=
    (V.many.inj (Except.ok.inj (cooked.symm.trans cooked'))).2.2
  exact ⟨by rwa [← eq1],by rwa [← eq2]⟩

end Rule.Friendly.Evidence
