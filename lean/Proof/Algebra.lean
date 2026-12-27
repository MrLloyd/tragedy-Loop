import Model.Algebra
import Proof.Movement
namespace Forward

theorem compatible_perm {ms ns : List Move} (h : ms.Perm ns) :
    compatible ms = compatible ns := by
  apply Bool.eq_iff_iff.mpr
  simp only [compatible_iff,h.mem_iff]

theorem movement_perm (c : Config) (b : Board) (lim : Limits) {ms ns : List Move} (h : ms.Perm ns) :
    movementOptions c b lim ms = movementOptions c b lim ns := by
  have same : ∀ p : Move → Bool, ms.any p = ns.any p := by
    intro p
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,h.mem_iff]
  simp only [movementOptions,compatible_perm h,same]
end Forward
