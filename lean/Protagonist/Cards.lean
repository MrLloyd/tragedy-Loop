import Calculus.Laws

/-! G6 的保序手牌子列与落点单射同步构造。每次只延伸已有支持的配对。 -/
namespace Joint.Cards
open Rule Rule.Space

abbrev Support := V → V → Bool

def paired (e : Support) : List V → List V → Prop
  | [], [] => True
  | a::as, b::bs => e a b = true ∧ paired e as bs
  | _, _ => False

def assign (e : Support) : List V → List V → List (List V)
  | [], _ => [[]]
  | a::as, ys =>
    (ys.filter (e a)).flatMap fun b =>
      (assign e as (ys.erase b)).map (b::·)

/-- 无兼容位置的实例不参与手牌组合。若有同种不同实例，分别保留。 -/
def rows (e : Support) (k : Nat) (hand places : List V) :=
  let ys := uniq places
  let xs := (uniq hand).filter fun a => ys.any (e a)
  (selections k xs).flatMap fun sel =>
    (assign e sel ys).map (sel ++ ·)

theorem assign_iff (e : Support) (as bs ys : List V) :
    bs ∈ assign e as ys ↔ bs ∈ injections as.length ys ∧ paired e as bs := by
  induction as generalizing bs ys with
  | nil => cases bs <;> simp [assign, paired, injections]
  | cons a as ih =>
    cases bs with
    | nil => simp [assign, paired]
    | cons b bs =>
      simp only [assign, List.length_cons, injections, List.mem_flatMap,
        List.mem_filter, List.mem_map, List.cons.injEq, paired, ih]
      constructor
      · rintro ⟨_,⟨hy,he⟩,_,⟨hi,hp⟩,rfl,rfl⟩
        exact ⟨⟨_,hy,_,hi,rfl,rfl⟩,he,hp⟩
      · rintro ⟨⟨_,hy,_,hi,rfl,rfl⟩,he,hp⟩
        exact ⟨_,⟨hy,he⟩,_,⟨hi,hp⟩,rfl,rfl⟩

private theorem compatible (e : Support) {as bs ys : List V}
    (ok : paired e as bs) (sub : bs ⊆ ys) :
    ∀ a ∈ as, ys.any (e a) = true := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨h,tail⟩ := ok
      obtain ⟨hb,rest⟩ := List.cons_subset.mp sub
      intro x hx
      rcases List.mem_cons.mp hx with head|mem
      · exact List.any_eq_true.mpr ⟨b,hb,head.symm ▸ h⟩
      · exact ih tail rest x mem

/-- 此式不依赖求值器。左式为实际只生成有支持行的算法，
右式为两因子原始全域按配对关系筛选所得的数学集合。 -/
theorem rows_exact (e : Support) (k : Nat) (xs ys row : List V) :
    row ∈ rows e k xs ys ↔
    row ∈ (Domain.cross (.choose k xs) (.inject k ys)).enumerate ∧
    paired e (row.take k) (row.drop k) := by
  simp only [rows, List.mem_flatMap, List.mem_map, assign_iff, Domain.enumerate]
  constructor
  · rintro ⟨as,ha,bs,⟨hb,hp⟩,rfl⟩
    obtain ⟨length,sub⟩ := (mem_selections ..).mp ha
    rw [length] at hb
    refine ⟨⟨as,(mem_selections ..).mpr ⟨length,sub.trans List.filter_sublist⟩,bs,hb,rfl⟩,?_⟩
    simpa [← length] using hp
  · rintro ⟨⟨as,ha,bs,hb,rfl⟩,hp⟩
    obtain ⟨length,sub⟩ := (mem_selections ..).mp ha
    rw [← length, List.take_left, List.drop_left] at hp
    have within := ((mem_injections _ _ _ (nodup_uniq ys)).mp hb).2.2
    have supported := compatible e hp within
    have keep := sub.filter (fun a => (uniq ys).any (e a))
    rw [List.filter_eq_self.mpr supported] at keep
    exact ⟨as,(mem_selections ..).mpr ⟨length,keep⟩,bs,⟨length.symm ▸ hb,hp⟩,rfl⟩

end Joint.Cards
