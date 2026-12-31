import Protagonist.ModuleProof

/-! 联立实现以有限域保存赋值。这里把成功读回为单值函数，并给出反向构造。
    对上游只需证明每个被读取的原始槽、日期和来源选择在其局部表成立。 -/

namespace Joint.ModuleSupport
open Support

abbrev Value := String → String
def values (ρ : Value) (axes : List Axis) : Domain :=
  axes.map fun a => (a.1,ρ a.1)

def Allows (ρ : Value) (f : Factor) := values ρ f.axes ∈ f.table.rows

private theorem seen_iff (a : Atom) (xs ys : Domain) :
    a ∈ List.eraseDups.loop xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [List.eraseDups.loop]
  | cons x xs ih =>
    rw [List.eraseDups.loop]
    split
    · rename_i found
      have mem := List.elem_iff.mp found
      rw [ih,List.mem_cons]
      by_cases h : a = x
      · simp [h,mem]
      · simp [h]
    · simp only [ih,List.mem_cons]
      rw [or_left_comm,or_assoc]

theorem seed_iff (fs : List Factor) (a : Atom) :
    a ∈ (seed fs).domain ↔ ∃ f ∈ fs, a ∈ f.axes.flatMap atoms := by
  simp only [seed,List.eraseDups,seen_iff,List.not_mem_nil,or_false]
  exact List.mem_flatMap

private theorem lookup_eq {v : Domain} (one : Network.Single v)
    {a : Atom} (h : a ∈ v) : v.lookup a.1 = some a.2 := by
  induction v with
  | nil => contradiction
  | cons b v ih =>
    rw [List.lookup_cons]
    by_cases eq : a.1 = b.1
    · have same := one a h b List.mem_cons_self eq
      simp [same]
    · have ne : a ≠ b := fun e => eq (congrArg Prod.fst e)
      have rest := (List.mem_cons.mp h).resolve_left ne
      have sub : Network.Single v :=
        fun x hx y hy => one x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
      simp [show (a.1 == b.1) = false from by simp [eq],ih sub rest]

private theorem recover {v : Domain} {axes : List Axis} {row : Domain}
    (one : Network.Single v) (ok : Box axes row) (incl : row ⊆ v) :
    values (fun k => (v.lookup k).getD "") axes = row := by
  induction axes generalizing row with
  | nil => simp [Box] at ok; simp [values,ok]
  | cons a axes ih =>
    obtain ⟨x,hx,xs,hs,rfl⟩ := ok
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have parts := List.cons_subset.mp incl
    have value : v.lookup a.1 = some i := lookup_eq one parts.1
    change (a.1,(v.lookup a.1).getD "") :: values (fun k => (v.lookup k).getD "") axes = _
    rw [value,ih hs parts.2]
    rfl

theorem simultaneous (fs : List Factor) :
    joint fs = true ↔ ∃ ρ : Value, ∀ f ∈ fs, Allows ρ f := by
  rw [joint_iff]
  constructor
  · rintro ⟨v,one,_,ok⟩
    refine ⟨fun k => (v.lookup k).getD "",?_⟩
    intro f hf
    obtain ⟨row,box,accept,incl⟩ := ok f hf
    unfold Allows
    rw [recover one box incl, Factor.row_iff]
    exact ⟨box,accept⟩
  · rintro ⟨ρ,each⟩
    let v := (seed fs).domain.filter fun x => x.2 == ρ x.1
    have fixed : ∀ x ∈ v, x.2 = ρ x.1 :=
      fun _ hx => beq_iff_eq.mp (List.mem_filter.mp hx).2
    have one : Network.Single v := by
      intro a ha b hb eq
      exact Prod.ext eq (by rw [fixed a ha,fixed b hb,eq])
    refine ⟨v,one,fun _ hx => (List.mem_filter.mp hx).1,?_⟩
    intro f hf
    obtain ⟨box,accept⟩ := (f.row_iff _).mp (each f hf)
    refine ⟨_,box,accept,?_⟩
    intro a ha
    refine List.mem_filter.mpr ⟨(seed_iff fs a).mpr ⟨f,hf,(box_shape box).2 ha⟩,?_⟩
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    exact beq_self_eq_true _

theorem guard_allows (ρ : Value) (key : String) (b : Bool) :
    Allows ρ (guardRow key b) ↔ ρ "守卫" = "1" ∧ b = true := by
  rw [Allows,guard_iff]
  simp [guardRow,Factor.guard,values]

theorem test_allows (ρ : Value) (key : String) (t : Test) :
    Allows ρ (t.require key) ↔ ρ t.axis.1 ∈ t.axis.2 ∧ t.holds (ρ t.axis.1) = true :=
  Factor.unary_iff _ _ _ _

theorem pair_allows (ρ : Value) (key : String) (a b : Axis) (ok : String → String → Bool) :
    Allows ρ (pairRow key a b ok) ↔
      ρ a.1 ∈ a.2 ∧ ρ b.1 ∈ b.2 ∧ ok (ρ a.1) (ρ b.1) = true := by
  by_cases h : a.1 = b.1
  · rw [Allows,pairRow,dif_pos h,← h]
    change [(a.1,ρ a.1)] ∈ (Factor.unary key a _).table.rows ↔ _
    rw [Factor.unary_iff]
    simp
  · rw [Allows,pairRow,dif_neg h]
    exact Factor.binary_iff _ _ _ _ _ _ _

theorem sources_iff (ρ : Value) (key : String) (ts : List Test) :
    (∀ f ∈ someRows key ts, Allows ρ f) ↔
      ρ ("来源/" ++ key) ∈ numbers ts.length ∧
      ∀ t i, (t,i) ∈ ts.zipIdx →
        ρ t.axis.1 ∈ t.axis.2 ∧ (ρ ("来源/" ++ key) = toString i → t.holds (ρ t.axis.1) = true) := by
  cases ts with
  | nil => simp [someRows,guard_allows,numbers]
  | cons t ts =>
    simp only [someRows,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.forall_mem_map,
      Prod.forall,pair_allows,Bool.or_eq_true,bne_iff_ne]
    constructor
    · intro h
      have first := h t 0 (by simp)
      refine ⟨first.1,fun u i mem => ⟨(h u i mem).2.1,?_⟩⟩
      exact fun eq => (h u i mem).2.2.resolve_left (fun ne => ne eq)
    · rintro ⟨sel,each⟩ u i mem
      refine ⟨sel,(each u i mem).1,?_⟩
      by_cases eq : ρ ("来源/" ++ key) = toString i
      · exact Or.inr ((each u i mem).2 eq)
      · exact Or.inl eq

theorem some_source {ρ : Value} {key : String} {ts : List Test}
    (all : ∀ f ∈ someRows key ts, Allows ρ f) :
    ∃ t ∈ ts, t.holds (ρ t.axis.1) = true := by
  obtain ⟨index,each⟩ := (sources_iff ρ key ts).mp all
  obtain ⟨i,h,eq⟩ := List.mem_map.mp index
  have lt := List.mem_range.mp h
  have found : (ts[i],i) ∈ ts.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [lt])
  exact ⟨ts[i],List.getElem_mem lt,(each _ _ found).2 eq.symm⟩

end Joint.ModuleSupport
