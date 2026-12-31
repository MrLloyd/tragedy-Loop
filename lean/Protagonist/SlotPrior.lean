import Protagonist.SlotSupport
import Protagonist.ModuleDecimal
import Protagonist.ScheduleRecovery

/-! 编址前的主谋限制。为同一原配人构造一份贯穿全列的共同支持。
    同区即取同区，其余取流言。只使用实际同轮不能有两个异区点这一必要条件。 -/
namespace Joint.SlotPrior
open Support
set_option maxRecDepth 26000
set_option maxHeartbeats 1800000

variable {a : String} {gs : List Gain} {q : Query}

def Pairs (a : String) (gs : List Gain) : Prop :=
  gs.Pairwise fun g h => h.cycle = g.cycle → a ∈ g.here ∨ a ∈ h.here

def route (a : String) (g : Gain) : String :=
  if a ∈ g.here then "同区" else "流言"

def assignment (a : String) (gs : List Gain) : Domain :=
  (master,a)::gs.zipIdx.map fun (g,i) => (originVar i,route a g)

theorem distinct (i : Nat) : master ≠ originVar i := by
  intro eq
  have h := congrArg String.data eq
  rw [originVar,String.data_append] at h
  have first := congrArg List.head? h
  exact (by decide : (some '主' : Option Char) ≠ some '⑤') first

theorem inject {i j : Nat} (e : originVar i = originVar j) : i = j := by
  have h := congrArg String.data e
  rw [originVar,originVar,String.data_append,String.data_append,List.append_cancel_left_eq] at h
  have z : toString i = toString j := congrArg String.mk h
  have n := congrArg String.toNat? z
  simpa only [ModuleSupport.decimal_index,Option.some.injEq] using n

theorem here {i g} (pos : (g,i) ∈ gs.zipIdx) :
    (originVar i,route a g) ∈ assignment a gs :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,pos,rfl⟩)

theorem primary {x : Atom} (mem : x ∈ assignment a gs) (f : x.1 = master) :
    x = (master,a) := by
  rcases List.mem_cons.mp mem with same | side
  · exact same
  obtain ⟨⟨g,i⟩,_,rfl⟩ := List.mem_map.mp side
  exact (distinct i f.symm).elim

theorem at_origin {x : Atom} {i g} (mem : x ∈ assignment a gs) (pos : (g,i) ∈ gs.zipIdx)
    (f : x.1 = originVar i) : x = (originVar i,route a g) := by
  rcases List.mem_cons.mp mem with rfl | side
  · exact (distinct i f).elim
  obtain ⟨⟨h,j⟩,read,rfl⟩ := List.mem_map.mp side
  have eq : j = i := inject f
  subst j
  have same : h = g := Option.some.inj
    ((List.mem_zipIdx_iff_getElem?.mp read).symm.trans (List.mem_zipIdx_iff_getElem?.mp pos))
  subst h
  rfl

theorem survives {people : List String} (listed : a ∈ people) (pair : Pairs a gs) :
    let (b,rs) := networkFormula people gs
    assignment a gs ⊆ (propagate rs b).domain := by
  unfold networkFormula
  dsimp only
  apply (propagate_iff (v := assignment a gs) ?_ _).mpr
  · intro x m
    rcases List.mem_cons.mp m with rfl | side
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,listed,rfl⟩)
    obtain ⟨⟨g,i⟩,pos,rfl⟩ := List.mem_map.mp side
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨_,pos,?_⟩
    by_cases close : a ∈ g.here <;> simp [route,close]
  intro r hr
  simp only [List.mem_append,List.mem_map,List.mem_flatMap,List.mem_filterMap] at hr
  rcases hr with ⟨⟨g,i⟩, pos,rfl⟩ | ⟨⟨g,i⟩, left, ⟨h,j⟩,right,keep⟩
  · intro x m f
    refine ⟨[(master,a),(originVar i,route a g)],?_,?_,?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨_,listed,List.mem_map.mpr ⟨route a g,?_,rfl⟩⟩
      by_cases close : a ∈ g.here <;> simp [route,close]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at f ⊢
      exact f.imp (primary m) (at_origin m pos)
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl
      · exact List.mem_cons_self ..
      · exact here pos
  · dsimp only at keep
    split at keep <;> try contradiction
    rename_i good
    cases keep
    obtain ⟨lt,eq⟩ := Bool.and_eq_true_iff.mp good
    have disj : a ∈ g.here ∨ a ∈ h.here := by
      obtain ⟨b,v⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp left)
      obtain ⟨c,w⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp right)
      have seen := List.pairwise_iff_getElem.mp pair i j b c (of_decide_eq_true lt)
      simp only [v,w] at seen
      exact seen (eq_of_beq eq)
    intro x m f
    refine ⟨[(originVar i,route a g),(originVar j,route a h)],?_,?_,?_⟩
    · by_cases first : a ∈ g.here
      · by_cases second : a ∈ h.here <;> simp [route,first,second]
      · simp [route,first,disj.resolve_left first]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at f ⊢
      exact f.imp (at_origin m left) (at_origin m right)
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl
      · exact here left
      · exact here right

theorem inferred (listed : a ∈ q.seed.board.map Prod.fst ++ ["神灵","转校生"])
    (pair : Pairs a (gainsOf q)) : (master,a) ∈ (inference q).domain := by
  rw [inference_eq]
  exact survives ((Session.erase_mem _ _ []).mpr (.inl listed)) pair (List.mem_cons_self ..)

end Joint.SlotPrior
