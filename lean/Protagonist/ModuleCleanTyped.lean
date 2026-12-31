import Protagonist.ModuleCleanStep
import Rules.ProgressCursor

/-! 公开格类型不含自由文本，阶段一项除外。阶段名称沿既有正向可达证明
    落在 liveNames 或终局，由实际字段查找转回整值检查。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Machine Origin
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

def visibleType : Ty → Bool
  | .nat | .bit => true
  | .key s => publishedSort s
  | .pair a b => visibleType a && visibleType b
  | .many _ t | .opt t => visibleType t

theorem public_types : publicKeys.all (fun k => k == "phase" ||
    (Round.program.schema.find? (·.name == k)).any (fun f => visibleType f.ty)) = true := by
  decide +kernel

theorem sound_type {v t} (ok : Typed v t) (clean : visibleType t = true) (valid : Good v) :
    checks (fun _ => true) v = true := by
  induction t generalizing v with
  | nat => obtain ⟨_,rfl⟩ := typed_nat ok;rfl
  | bit => obtain ⟨_,rfl⟩ := typed_bit ok;rfl
  | key s =>
    obtain ⟨_,rfl⟩ := typed_key ok
    rw [visibleType] at clean
    rw [Good,checks,clean] at valid
    exact valid
  | pair a b ia ib =>
    obtain ⟨_,_,rfl,x,y⟩ := typed_pair ok
    rw [visibleType,Bool.and_eq_true] at clean
    rw [Good,checks,Bool.and_eq_true] at valid
    exact Bool.and_eq_true_iff.mpr ⟨ia x clean.1 valid.1,ib y clean.2 valid.2⟩
  | many k t ih =>
    obtain ⟨_,rfl,each⟩ := typed_many ok
    rw [Good,checks_many] at valid
    rw [checks_many]
    exact List.all_eq_true.mpr fun x m => ih (each _ m) clean (List.all_eq_true.mp valid x m)
  | opt t ih =>
    rcases typed_opt ok with rfl|⟨_,rfl,inner⟩
    · rfl
    · rw [checks]
      rw [Good,checks] at valid
      exact ih inner clean valid

variable {j : Lean.Json} {root s : State} {n : Normal} {l : Label}

theorem known_phase (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reachable : Reach Round.program root s) :
    ∃ u, s.now.lookup "phase" = some (.key "文本" u) ∧ u ≠ ";" := by
  have result := Progress.reached_closed Invariant.installed_verify init reachable
  unfold Progress.Closed at result
  cases e : s.pc <;> rw [e] at result
  · obtain ⟨a,mem,look⟩ := result
    exact ⟨_,look,fun eq => (by decide : ";" ∉ Progress.liveNames) (eq ▸ mem)⟩
  · exact ⟨_,result.1,by decide⟩

theorem protected_path (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (start : Stable (snapshot root)) (reachable : Reach Round.program root s) :
    Protected s.now := by
  intro k m v hit
  have valid := (stable_path init start reachable).1 k v hit
  have typed := List.all_eq_true.mp public_types k m
  rcases Bool.or_eq_true_iff.mp typed with phase|found
  · have eq : k = "phase" := beq_iff_eq.mp phase
    subst k
    obtain ⟨a,read,ne⟩ := known_phase init reachable
    cases Option.some.inj (hit.symm.trans read)
    simp [checks,ne]
  · have good : (Round.program.schema.find? (·.name == k)).any (fun f => visibleType f.ty) = true := found
    cases look : Round.program.schema.find? (·.name == k) with
    | none => rw [look] at good;contradiction
    | some f =>
      rw [look] at good
      obtain ⟨u,read,well⟩ := (Invariant.reachable_layout init reachable).1.1 k f look
      cases Option.some.inj (hit.symm.trans read)
      exact sound_type well good valid

theorem actual_run (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (path : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (lab : l ∈ n.labels) :
    ∃ t, execute Round.program s n l = .ok t ∧ Reach Round.program root t := by
  obtain ⟨_,pc,_⟩ := normalized_offer norm
  have live : outcome s = none := by rw [outcome,pc]
  have ready := (reachable_modes j s ⟨_,init,path⟩ live).2.1
  obtain ⟨m,read,_,each⟩ := generated Invariant.installed_verify
    (Invariant.reachable_layout init path).1 ready
  cases Option.some.inj (Except.ok.inj (read.symm.trans norm))
  obtain ⟨t,ran⟩ := each _ lab
  exact ⟨_,ran,.extend path (edge_iff.mpr ⟨_,norm,lab,ran⟩)⟩

end Joint.ModuleSupport.Delta
