import Protagonist.ModuleDecimal

/-! 制作部分赋值的扩域。保留的是槽值与预定项，不要求它们在新表中的下标不变。
    来源选择器仅依证据出现次序命名，扩域前后保持同一个选择。 -/
namespace Joint.ModuleSupport
open Support

structure Wider (p q : Scope) : Prop where
  mode : p.m = q.m
  plan : p.plan = q.plan
  names : p.names = q.names
  target : p.target = q.target
  extras : q.extras = none ∨ q.extras = p.extras
  choices : ∀ a, p.options a ⊆ q.options a
  filled : ∀ a, q.options a ≠ [] → p.options a ≠ []

structure Transfer (p q : Scope) (ρ σ : Value) : Prop extends Wider p q where
  guard : ρ "守卫" = σ "守卫"
  sources : ∀ k, ρ ("来源/" ++ k) = σ ("来源/" ++ k)
  pick : ∀ a, p.options a ≠ [] → ∃ r, ρ (p.axis a).1 ∈ (p.axis a).2 ∧
    σ (q.axis a).1 ∈ (q.axis a).2 ∧ SlotAt p ρ a r ∧ SlotAt q σ a r

structure DayRead (p q : Scope) (ρ σ : Value) (d : Nat) (title : String) where
  t : Item
  first : ρ ("预定/" ++ toString d) ∈ numbers (items p d title).length
  next : σ ("预定/" ++ toString d) ∈ numbers (items q d title).length
  before : readItem (items p d title) (ρ ("预定/" ++ toString d)) = some t
  after : readItem (items q d title) (σ ("预定/" ++ toString d)) = some t

variable {p q : Scope} {ρ σ : Value}

namespace Wider
theorem initial (h : Wider p q) (a : String) (r : Slot) : p.initial a r = q.initial a r := by
  simp only [Scope.initial,h.mode,h.target]

theorem dealt (h : Wider p q) (b : Panel) (a : String) (r : Slot) : p.dealt b a r = q.dealt b a r := by
  simp only [Scope.dealt,Scope.face,h.initial,h.plan]

theorem current (h : Wider p q) (b : Panel) (a : String) (r : Slot) :
    p.current b a r = q.current b a r := by
  simp only [Scope.current,h.dealt,h.plan]

theorem possible (h : Wider p q) {s : Panel} {a r : String}
    (hit : p.possible s a r = true) : q.possible s a r = true := by
  obtain ⟨t,mem,yes⟩ := List.any_eq_true.mp hit
  exact List.any_eq_true.mpr ⟨t,h.choices a mem,by simpa only [h.current] using yes⟩

theorem certain (h : Wider p q) {s : Panel} {a r : String}
    (hit : q.certain s a r = true) : p.certain s a r = true := by
  apply List.all_eq_true.mpr
  intro t mem
  simpa only [h.current] using List.all_eq_true.mp hit t (h.choices a mem)

end Wider

theorem axis_present {a : String} (mem : ρ (p.axis a).1 ∈ (p.axis a).2) : p.options a ≠ [] := by
  intro empty
  simp [Scope.axis,empty,numbers] at mem

theorem axis_read {a : String} {r : Slot}
    (atSlot : SlotAt p ρ a r) : r ∈ p.options a := by
  simp only [SlotAt,Scope.read,Bind.bind,Option.bind_eq_some] at atSlot
  obtain ⟨_,_,hit⟩ := atSlot
  exact List.mem_of_getElem? hit

theorem allows_unary (ρ : Value) (tag : String) (a : Axis) (f : String → Bool) :
    Allows ρ (Factor.unary tag a f) ↔ ρ a.1 ∈ a.2 ∧ f (ρ a.1) = true :=
  Factor.unary_iff _ _ _ _

theorem holds_one (ρ : Value) (f : Factor) : Holds ρ [f] ↔ Allows ρ f := by simp [Holds]
theorem holds_cons (ρ : Value) (f : Factor) (fs : List Factor) :
    Holds ρ (f::fs) ↔ Allows ρ f ∧ Holds ρ fs := by simp [Holds]
theorem holds_map {α : Type} (ρ : Value) (xs : List α) (f : α → Factor) :
    Holds ρ (xs.map f) ↔ ∀ a ∈ xs, Allows ρ (f a) := by simp [Holds]

def Same (ρ σ : Value) (u v : Test) :=
  ρ u.axis.1 ∈ u.axis.2 →
    σ v.axis.1 ∈ v.axis.2 ∧ u.holds (ρ u.axis.1) = v.holds (σ v.axis.1)

theorem Transfer.slot (h : Transfer p q ρ σ) (a : String) (f g : Slot → Bool)
    (eq : ∀ r, f r = g r) : Same ρ σ (p.slot a f) (q.slot a g) := by
  intro mem
  obtain ⟨r,_,present,first,next⟩ := h.pick a (axis_present (p := p) (ρ := ρ) mem)
  refine ⟨present,?_⟩
  unfold SlotAt at first next
  simp only [Scope.slot,first,next,Option.any,eq]

theorem Transfer.role (h : Transfer p q ρ σ) (a : String) (b : Panel)
    (f g : String → Bool) (eq : ∀ r, f r = g r) : Same ρ σ (p.atRole b a f) (q.atRole b a g) := by
  apply h.slot
  intro r
  simp only [h.toWider.current,eq]

theorem Same.positive {u v : Test} {k : String} (h : Same ρ σ u v)
    (good : Allows ρ (u.require k)) : Allows σ (v.require k) := by
  rw [test_allows] at good ⊢
  exact ⟨(h good.1).1,(h good.1).2 ▸ good.2⟩

theorem Same.negative {u v : Test} {k : String} (h : Same ρ σ u v)
    (good : Allows ρ (u.deny k)) : Allows σ (v.deny k) := by
  rw [Test.deny,allows_unary] at good ⊢
  exact ⟨(h good.1).1,by simpa only [(h good.1).2] using good.2⟩

structure Parallel (ρ σ : Value) (xs ys : List Test) : Prop where
  size : xs.length = ys.length
  each : ∀ (i : Nat) u v, xs[i]? = some u → ys[i]? = some v → Same ρ σ u v

namespace Parallel
variable {xs ys as' bs : List Test}

theorem mapped {α : Type} {f g : α → Test} {xs : List α}
    (h : ∀ a ∈ xs, Same ρ σ (f a) (g a)) : Parallel ρ σ (xs.map f) (xs.map g) := by
  refine ⟨by simp,?_⟩
  intro i u v first next
  rw [List.getElem?_map] at first next
  obtain ⟨a,m,rfl⟩ := Option.map_eq_some'.mp first
  rw [m] at next
  cases next
  exact h _ (List.mem_of_getElem? m)

theorem nil : Parallel ρ σ [] [] := ⟨rfl,by simp⟩

theorem append (left : Parallel ρ σ xs ys) (right : Parallel ρ σ as' bs) :
    Parallel ρ σ (xs ++ as') (ys ++ bs) := by
  refine ⟨by simp [left.size,right.size],?_⟩
  intro i a b m n
  by_cases small : i < xs.length
  · rw [List.getElem?_append_left small] at m
    rw [List.getElem?_append_left (left.size ▸ small : i < ys.length)] at n
    exact left.each _ _ _ m n
  · rw [List.getElem?_append_right (Nat.le_of_not_lt small)] at m
    rw [List.getElem?_append_right (by rw [← left.size];omega : ys.length ≤ i),← left.size] at n
    exact right.each _ _ _ m n

theorem previous (h : Parallel ρ σ xs ys) {i : Nat} {v : Test} (m : ys[i]? = some v) :
    ∃ u, xs[i]? = some u ∧ Same ρ σ u v := by
  have small : i < xs.length := h.size.symm ▸ (List.getElem?_eq_some_iff.mp m).choose
  have old := List.getElem?_eq_getElem small
  exact ⟨_,old,h.each i _ _ old m⟩

theorem deny {k : String} (h : Parallel ρ σ xs ys) (good : Holds ρ (xs.map (·.deny k))) :
    Holds σ (ys.map (·.deny k)) := by
  rw [holds_map] at good ⊢
  intro v mem
  obtain ⟨_,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,old,eq⟩ := h.previous hit
  exact eq.negative (good _ (List.mem_of_getElem? old))

theorem someRows_kept {k : String} (h : Parallel ρ σ xs ys)
    (source : ρ ("来源/" ++ k) = σ ("来源/" ++ k))
    (good : Holds ρ (someRows k xs)) : Holds σ (someRows k ys) := by
  obtain ⟨valid,all⟩ := (sources_iff _ _ _).mp good
  apply (sources_iff _ _ _).mpr
  refine ⟨by rwa [← h.size,← source],?_⟩
  intro v i mem
  obtain ⟨u,old,eq⟩ := h.previous (List.mem_zipIdx_iff_getElem?.mp mem)
  have part := all u i (List.mem_zipIdx_iff_getElem?.mpr old)
  exact ⟨(eq part.1).1,fun yes => (eq part.1).2 ▸ part.2 (source.trans yes)⟩

theorem settle_kept {k : String} {want base : Bool} (h : Parallel ρ σ xs ys)
    (tr : Transfer p q ρ σ) (good : Holds ρ (settle k want base xs)) :
    Holds σ (settle k want base ys) := by
  cases base with
  | true => simpa only [settle,↓reduceIte,holds_one,guard_allows,tr.guard] using good
  | false =>
    cases want with
    | true => exact h.someRows_kept (tr.sources k) good
    | false => exact h.deny good

end Parallel
end Joint.ModuleSupport
