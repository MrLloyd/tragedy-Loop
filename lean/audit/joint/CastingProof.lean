import Protagonist.Canonical
import Protagonist.Propagation

/-! 核验实际有限族的全称定理。此文件是独立核查，不更改生产程序。 -/
namespace Joint

namespace Family

theorem describes_prod (s : Family α) (t : Family β) (a : α) (b : β) :
    (s.prod t).describes (a,b) ↔ s.describes a ∧ t.describes b := by
  simp [prod,weave,map]

def Pointwise : List (Family α) → List α → Prop
  | [], [] => True
  | f::fs, a::as => f.describes a ∧ Pointwise fs as
  | _, _ => False

theorem seq_iff (fs : List (Family α)) (xs : List α) :
    (seq fs).describes xs ↔ Pointwise fs xs := by
  induction fs generalizing xs with
  | nil => cases xs <;> simp [seq,Pointwise,ofList]
  | cons h t ih =>
    cases xs <;> simp [seq,Pointwise,map,describes_prod,ih]

end Family

namespace Make

theorem assign_iff {α : Type} (g : Matching.Graph Slot) (stock : List Slot)
    (on : Bool) (other : Unit → Family α) (ys : List Slot) (a : α) :
    (assign g stock on other).describes (ys,a) ↔
    ∃ xs, Matching.Valid g stock xs ∧ (other ()).describes a ∧ (labels stock xs).describes ys := by
  unfold assign
  dsimp only
  split
  · rename_i hzero
    constructor
    · simp [Family.ofList]
    · rintro ⟨xs,hx,_⟩
      obtain ⟨i,hi,_⟩ := (Matching.assignment_iff g stock xs on).mpr hx
      simp [of_decide_eq_true] at hzero
      omega
  · constructor
    · rintro ⟨⟨xs,b⟩,h,u,hu,eq⟩
      cases eq
      obtain ⟨hv,ha⟩ := (Family.describes_prod ..).mp h
      exact ⟨xs,(Matching.describes_assignments ..).mp hv,ha,hu⟩
    · rintro ⟨xs,hv,ha,hw⟩
      exact ⟨(xs,a),(Family.describes_prod ..).mpr
        ⟨(Matching.describes_assignments ..).mpr hv,ha⟩,ys,hw,rfl⟩

theorem assigned_pages_iff {α : Type} (g : Matching.Graph Slot) (stock : List Slot)
    (on : Bool) (other : Unit → Family α) (ys : List Slot) (a : α) :
    (∃ i, i < (assign g stock on other).size ∧ (assign g stock on other).get i = some (ys,a)) ↔
    ∃ xs, Matching.Valid g stock xs ∧ (other ()).describes a ∧ Family.Pointwise
      (xs.map (writing stock)) ys := by
  rw [← Family.exact,assign_iff]
  simp [labels,Family.seq_iff]

end Make

theorem loads {m : String} {plans ps : List Structure}
    (ok : plans.mapM (Make.loadSlots m) = .ok ps) (p : Structure) :
    p ∈ ps ↔ ∃ a ∈ plans, Make.loadSlots m a = .ok p := by
  induction plans generalizing ps with
  | nil =>
    simp [pure,Except.pure] at ok
    subst ps
    simp
  | cons a rest ih =>
    rw [List.mapM_cons] at ok
    cases ha : Make.loadSlots m a with
    | error => simp [ha,Bind.bind,Except.bind] at ok
    | ok b =>
      cases hr : rest.mapM (Make.loadSlots m) with
      | error => simp [ha,hr,Bind.bind,Except.bind] at ok
      | ok bs =>
        simp [ha,hr,Bind.bind,Except.bind,pure,Except.pure] at ok
        subst ps
        simp [ih hr,ha,or_and_right,exists_or,eq_comm]

theorem preparation_pages_iff (s : Seed) (ps : List Structure) (cap : Nat)
    (allowed : AllowSlot) (shrink : Bool) (j : Lean.Json) (ok : prepare s = .ok ps) :
    (∃ i, i < (assemble s ps cap allowed shrink).size ∧
      (assemble s ps cap allowed shrink).get i = some j) ↔
    ∃ r ∈ Make.delayed s, ∃ a ∈ Make.structures s.m, ∃ p, Make.loadSlots s.m a = .ok p ∧
      (Make.branch s r p cap allowed shrink).describes j := by
  rw [← Family.exact,assemble_exact]
  constructor
  · rintro ⟨r,hr,p,hp,h⟩
    obtain ⟨a,ha,he⟩ := (loads (m := s.m) (plans := Make.structures s.m) ok p).mp hp
    exact ⟨r,hr,a,ha,p,he,h⟩
  · rintro ⟨r,hr,a,ha,p,he,h⟩
    exact ⟨r,hr,p,(loads (m := s.m) (plans := Make.structures s.m) ok p).mpr ⟨a,ha,he⟩,h⟩

#print axioms Matching.mask_iff
#print axioms Matching.remaining_iff
#print axioms Matching.assignment_iff
#print axioms Matching.enabled_iff_late_filter
#print axioms Make.assigned_pages_iff
#print axioms preparation_pages_iff
#print axioms Support.propagate_iff

end Joint
