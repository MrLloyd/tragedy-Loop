import Protagonist.ModuleCleanValue

/-! F4 的公开语法只读这两侧的已授字段。制表后的逐词检查传到完整键和值。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Space.Safety Rule.Deal.Evidence
set_option maxRecDepth 23000
set_option maxHeartbeats 2500000

def publicField (w : Rule.View) (k : String) : Bool :=
  match w with
  | .now | .frozen => publicKeys.contains k
  | .past => false

theorem publicGrants : publicKeys.all (fun k =>
    (grant Round.program.schema 310 .now k).isSome &&
    (grant Round.program.schema 310 .frozen k).isSome) = true := by decide +kernel

theorem protected_read {snap : Snapshot} (n : Protected snap.now) (f : Protected snap.frozen) :
    ∀ w k, publicField w k = true → ∀ v, readAt (Rule.Source.view snap) w k = .ok v →
      checks (fun _ => true) v = true := by
  intro w k allowed v read
  have mem : k ∈ publicKeys := by cases w <;> simp_all only [publicField,List.contains_iff_mem,
    Bool.false_eq_true]
  obtain ⟨now,frozen⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp publicGrants _ mem)
  obtain ⟨_,readNow⟩ := Option.isSome_iff_exists.mp now
  obtain ⟨_,readFrozen⟩ := Option.isSome_iff_exists.mp frozen
  cases w with
  | now =>
    rw [readAt,Rule.Source.view,restrict,visible_lookup readNow] at read
    exact n k mem v (need_hit read)
  | frozen =>
    rw [readAt,Rule.Source.view,restrict,visible_lookup readFrozen] at read
    exact f k mem v (need_hit read)
  | past => contradiction

theorem protected_unit : ∀ k v, Origin.unitEnv.lookup k = some v →
    checks (fun _ => true) v = true := by
  intro k v read
  rw [Origin.unitEnv,List.lookup_cons] at read
  split at read
  · cases read;rfl
  · contradiction

theorem protected_words {k} (checked : checks (fun _ => true) (words k) = true) : ";" ∉ k := by
  rw [words,checks_many] at checked
  intro mem
  have no := List.all_eq_true.mp checked _ (List.mem_map_of_mem mem)
  simp [checks] at no

theorem protected_table {xs} (checked : checks (fun _ => true) (table xs) = true) : Clean xs := by
  rw [table,checks_many] at checked
  intro k v seen
  have both := List.all_eq_true.mp checked _ (List.mem_map_of_mem seen)
  rw [cell,checks,Bool.and_eq_true] at both
  exact ⟨protected_words both.1,protected_words both.2⟩

end Joint.ModuleSupport.Delta
