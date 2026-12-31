import Protagonist.Factor

/-! 固定受问外参再联接。行号按表次序保留，包括内容相同的不同位置。
    空表族的唯一证人为长度零的选择，结论不越过本层地址。 -/
namespace Joint.Support.Network

def consistent (d : Domain) : Bool :=
  d.all fun x => d.all fun y => x.1 != y.1 || x.2 == y.2

theorem consistent_iff (d : Domain) : consistent d = true ↔ Single d := by
  simp only [consistent,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · intro h x hx y hy e
    exact Prod.ext e ((h x hx y hy).resolve_left (fun h => h e))
  · intro h x hx y hy
    by_cases e : x.1 = y.1
    · exact Or.inr (congrArg Prod.snd (h x hx y hy e))
    · exact Or.inl e

def inside (d w : Domain) : Bool := w.all d.contains

theorem inside_iff (d w : Domain) : inside d w = true ↔ w ⊆ d := by
  simp only [inside,List.all_eq_true,List.contains_iff]
  exact ⟨fun h _ => h _, fun h _ hx => h hx⟩

/-- 先试一行，再搜索剩余表。不要把每个外参独立投影后相乘。 -/
def seek (d : Domain) (w : Domain) : List Relation → Option (List Nat)
  | [] => if inside d w && consistent w then some [] else none
  | r :: rs => r.rows.zipIdx.findSome? fun (row,i) =>
    if inside d row && consistent (row ++ w) then
      (seek d (row ++ w) rs).map (i :: ·)
    else none

def Realizes (d w : Domain) (rs : List Relation) : Prop :=
  ∃ v : Domain, Single v ∧ w ⊆ v ∧ v ⊆ d ∧ ∀ r ∈ rs, ∃ row ∈ r.rows, row ⊆ v

theorem findSome_success {α β : Type} (xs : List α) (f : α → Option β) :
    (xs.findSome? f).isSome = true ↔ ∃ x ∈ xs, (f x).isSome = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f x <;> simp [List.findSome?,h,ih]

theorem map_present {α β : Type} (f : α → β) (x : Option α) :
    (x.map f).isSome = x.isSome := by cases x <;> rfl

theorem seek_exact (d w : Domain) (rs : List Relation) :
    (seek d w rs).isSome = true ↔ Realizes d w rs := by
  induction rs generalizing w with
  | nil =>
    simp [seek,Realizes,inside_iff,consistent_iff]
    constructor
    · rintro ⟨s,c⟩
      exact ⟨w,c,List.Subset.refl _,s⟩
    · rintro ⟨v,c,a,b⟩
      exact ⟨List.Subset.trans a b,fun x hx y hy => c x (a hx) y (a hy)⟩
  | cons r rs ih =>
    rw [seek,findSome_success]
    constructor
    · rintro ⟨⟨row,i⟩,hi,ok⟩
      have mem : row ∈ r.rows := by
        have := List.mem_map_of_mem (f := Prod.fst) hi
        simpa using this
      simp only at ok
      split at ok
      · rw [map_present,ih] at ok
        obtain ⟨v,c,a,b,tail⟩ := ok
        refine ⟨v,c,(List.append_subset.mp a).2,b,?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl|h
        · exact ⟨row,mem,(List.append_subset.mp a).1⟩
        · exact tail p h
      · contradiction
    · rintro ⟨v,c,a,b,each⟩
      obtain ⟨row,mem,sub⟩ := each r List.mem_cons_self
      have m : row ∈ r.rows.zipIdx.map Prod.fst := by simpa using mem
      obtain ⟨⟨u,i⟩,hi,eq⟩ := List.mem_map.mp m
      change u = row at eq
      subst u
      refine ⟨(row,i),hi,?_⟩
      have both := List.append_subset.mpr ⟨sub,a⟩
      have single : Single (row ++ w) := fun x hx y hy => c x (both hx) y (both hy)
      have ok := (inside_iff d row).mpr (List.Subset.trans sub b)
      simp only [ok,(consistent_iff _).mpr single,Bool.and_self,↓reduceIte,map_present,ih]
      exact ⟨v,c,both,b,fun t ht => each t (List.mem_cons_of_mem _ ht)⟩

def support (layer : Nat) (b : Branch) (fs : List Factor) (w : Domain) :=
  let (initial,rs) := BuildScan.finish (build layer b fs)
  let result := propagate rs initial
  seek result.domain w rs

theorem support_iff (layer : Nat) (b : Branch) (fs : List Factor) (w : Domain) :
    (support layer b fs w).isSome = true ↔
      ∃ v, Single v ∧ w ⊆ v ∧ v ⊆ b.domain ∧ Satisfies v fs := by
  simp only [support,built,seek_exact,Realizes]
  constructor
  · rintro ⟨v,c,a,s,ok⟩
    have good : Satisfies v fs := fun _ h => ok _ (List.mem_map_of_mem h)
    rw [← run_eq] at s
    exact ⟨v,c,a,(survives c good layer b).mp s,good⟩
  · rintro ⟨v,c,a,s,ok⟩
    have kept := (survives c ok layer b).mpr s
    rw [run_eq] at kept
    refine ⟨v,c,a,kept,?_⟩
    intro r hr
    obtain ⟨f,h,rfl⟩ := List.mem_map.mp hr
    exact ok f h

end Joint.Support.Network
