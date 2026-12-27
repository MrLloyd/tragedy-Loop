import Calculus.Laws
namespace Inverse
open Rule Rule.Machine

def children (p : Program) (s : State) : List State :=
  match normalize p s with
  | .ok (some n) => n.labels.filterMap fun l => (execute p s n l).toOption
  | _ => []

theorem child_iff {p s t} : t ∈ children p s ↔ ∃ l, step p s l = .ok t := by
  simp only [edge_iff]
  unfold children
  cases h : normalize p s with
  | error => simp
  | ok o =>
    cases o with
    | none => simp
    | some n =>
      simp only [List.mem_filterMap]
      have aux (l : Label) : (execute p s n l).toOption = some t ↔ execute p s n l = .ok t := by
        cases execute p s n l <;> simp [Except.toOption]
      simp [aux]

def layer (p : Program) (s : State) : Nat → List State
  | 0 => [s]
  | k+1 => (layer p s k).flatMap (children p)

theorem layers_iff {p s t} : (∃ k, t ∈ layer p s k) ↔ Reach p s t := by
  constructor
  · rintro ⟨k,h⟩
    induction k generalizing t with
    | zero => simp [layer] at h; subst t; exact .initial
    | succ k ih =>
      obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp h
      obtain ⟨l,hl⟩ := child_iff.mp ht
      exact .extend (ih hu) hl
  · intro hr
    induction hr with
    | initial => exact ⟨0,by simp [layer]⟩
    | extend h e ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k+1,List.mem_flatMap.mpr ⟨_,hk,child_iff.mpr ⟨_,e⟩⟩⟩
end Inverse
