import Protagonist.ModuleOrigins

/-! 检查条件不含来源函数。任意完整表都蕴含该条件，逆向时以同一个
    真实读点函数同时满足各表，因而可把分别取证的条件合并。 -/
namespace Joint.ModuleSupport.Origins
open Support

structure Check (ρ : Value) (rows : List Factor) (result : Prop) : Prop where
  read : ∀ σ, Holds (exactValue σ) rows → result
  write : result → Holds (exactValue ρ) rows

variable {ρ : Value} {xs ys : List Factor} {A B : Prop} {key : String} {ts : List Test}

theorem Check.iff (checked : Check ρ xs A) : Holds (exactValue ρ) xs ↔ A :=
  ⟨checked.read _,checked.write⟩

theorem Check.of_iff (h : ∀ σ, Holds (exactValue σ) xs ↔ A) : Check ρ xs A :=
  ⟨fun σ => (h σ).mp,(h _).mpr⟩

theorem Check.append (x : Check ρ xs A) (y : Check ρ ys B) :
    Check ρ (xs ++ ys) (A ∧ B) :=
  ⟨fun σ h => And.imp (x.read σ) (y.read σ) ((holds_append _ _ _).mp h),
    fun ab => (holds_append _ _ _).mpr (And.imp x.write y.write ab)⟩

theorem Check.cases {C : Prop} [Decidable C] (x : C → Check ρ xs A) (y : ¬C → Check ρ ys B) :
    Check ρ (if C then xs else ys) (if C then A else B) := by
  by_cases h : C
  · rw [if_pos h,if_pos h];exact x h
  · rw [if_neg h,if_neg h];exact y h

theorem Check.all {α : Type} {xs : List α} {f : α → List Factor} {R : α → Prop}
    (every : ∀ x ∈ xs, Check ρ (f x) (R x)) :
    Check ρ (xs.flatMap f) (∀ x ∈ xs, R x) :=
  ⟨fun σ h x m => (every x m).read σ ((holds_flatMap _ _ _).mp h x m),
    fun h => (holds_flatMap _ _ _).mpr (fun x m => (every x m).write (h x m))⟩

theorem Check.nil : Check ρ [] True :=
  ⟨fun _ _ => trivial,fun _ => empty_rows⟩

theorem Check.guard {b : Bool} : Check ρ [guardRow key b] (b = true) :=
  .of_iff (fun _ => by rw [holds_one,guard_allows];exact and_iff_right rfl)

theorem Check.guarded {b : Bool} (more : Check ρ xs A) :
    Check ρ (guardRow key b :: xs) (b = true ∧ A) :=
  Check.guard.append more

theorem face_zero (axes : Faces ts) (σ : Value) {t : Test} (mem : t ∈ ts) :
    exactValue σ t.axis.1 = "0" := by
  obtain ⟨a,eq⟩ := (axes t mem).2
  rw [eq]
  exact (show toString (0 : Nat) = "0" by decide +kernel)

theorem checks_some (axes : Faces ts) (selected : Holds (exactValue ρ) (someRows key ts) ↔ Selected ts) :
    Check ρ (someRows key ts) (Selected ts) := by
  refine ⟨?_,selected.mpr⟩
  intro σ found
  obtain ⟨t,mem,h⟩ := some_source found
  rw [face_zero axes σ mem] at h
  exact ⟨t,mem,h⟩

theorem checks_none (axes : Faces ts) :
    Check ρ (ts.map (·.deny key)) (¬Selected ts) := by
  apply Check.of_iff
  intro σ
  rw [holds_map]
  constructor
  · rintro every ⟨t,mem,h⟩
    have no := ((allows_unary _ _ _ _).mp (every t mem)).2
    change (!t.holds (exactValue σ t.axis.1)) = true at no
    rw [face_zero axes σ mem,h] at no
    contradiction
  · intro no t mem
    rw [Test.deny,allows_unary,face_zero axes σ mem]
    exact ⟨(axes _ mem).1,by rw [Bool.eq_false_iff.mpr (show t.holds "0" ≠ true from fun x => no ⟨t,mem,x⟩)];rfl⟩

theorem checks_settle (axes : Faces ts)
    (selected : Holds (exactValue ρ) (someRows key ts) ↔ Selected ts) {seen base : Bool} :
    Check ρ (settle key seen base ts) (seen = true ↔ base = true ∨ Selected ts) := by
  cases base with
  | true =>
    simp only [settle,↓reduceIte,true_or,iff_true]
    exact .guard
  | false =>
    cases seen with
    | true =>
      simp only [settle,↓reduceIte,Bool.false_eq_true,false_or,true_iff]
      exact checks_some axes selected
    | false =>
      simp only [settle,↓reduceIte,Bool.false_eq_true,false_or,false_iff]
      exact checks_none axes

end Joint.ModuleSupport.Origins
