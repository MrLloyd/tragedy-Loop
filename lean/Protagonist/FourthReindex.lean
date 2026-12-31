import Protagonist.FourthArrange

namespace Joint.Fourth.Arrange
open Lean Rule CastStage SlotRelation
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
  {xs ys stock spells : List Slot} {as bs : List String}

/-! 每个轴按真实 Family 的取值回送到同一制作。重排不要求槽排序或数值地址相同。 -/

theorem in_product {α β} {f : Family α} {w : Family β} {x y}
    (got : (f.prod w).get i = some (x,y)) : (f.prod w).describes (x,y) :=
  ((f.prod w).exact _).mpr ⟨_,(product_at got).2.2,got⟩

theorem in_seq {α} {fs : List (Family α)} {vs}
    (got : (Family.seq fs).get i = some vs) : (Family.seq fs).describes vs := by
  cases fs with
  | nil => exact List.mem_of_getElem? got
  | cons f fs =>
    rw [Family.seq] at got ⊢
    obtain ⟨⟨x,y⟩,here,rfl⟩ := Option.map_eq_some'.mp got
    exact ⟨_,in_product here,rfl⟩

theorem in_extras (dec : Decoded s g cap i d) :
    (Make.extras s g.roster g.p cap).describes d.ex := by
  have read := dec.2.2.2.2.2.1
  rw [Make.extras] at read ⊢
  obtain ⟨⟨x,y⟩,here,eq⟩ := Option.map_eq_some'.mp read
  exact ⟨_,in_product here,eq⟩

theorem in_axes (dec : Decoded s g cap i d) :
    (axes s g cap).describes (liftSlots d.alt,d.ds,d.ex) := by
  refine prod_iff.mpr ⟨?_,prod_iff.mpr ⟨in_seq dec.2.2.2.2.1,in_extras dec⟩⟩
  have got := dec.2.2.2.1
  have read := (outside_eq g).2 (i / (Matching.assignments g.graph g.stock true).size % (outside g).size)
  rw [got] at read
  exact List.mem_of_getElem? read

theorem assigned {α} {more : Unit → Family α} {a : α}
    (valid : g.exactTest xs = true)
    (extras : (more ()).describes a)
    (write : (Make.labels g.stock xs).describes spells) :
    (Make.assign g.graph g.stock true more).describes (spells,a) := by
  have fit := (g.exact_iff _).mp valid
  have addr := (Matching.describes_assignments _ _ _ true).mpr fit
  have positive : (Matching.assignments g.graph g.stock true).size ≠ 0 := by
    obtain ⟨_,hi,_⟩ := ((Matching.assignments g.graph g.stock true).exact _).mp addr
    omega
  unfold Make.assign
  dsimp only
  rw [if_neg (by simpa using positive)]
  exact ⟨(xs,a),prod_iff.mpr ⟨addr,extras⟩,spells,write,rfl⟩

theorem from_digits (valid : g.exactTest d.sem = true)
    (axesHit : (axes s g cap).describes (liftSlots d.alt,d.ds,d.ex))
    (spell : (Make.labels g.stock d.sem).describes d.raw)
    (order : (orderAxis s g).describes (d.dates,d.ns)) :
    (Make.branch s g.roster g.p cap g.allowed).describes (d.json s g) := by
  let other := fun _ : Unit => (calendar s g).prod (Make.extras s g.roster g.p cap)
  have ready : (Make.roles g.roster g.p g.allowed true other).describes (d.roles g,d.ds,d.ex) := by
    rw [g.roles_eq]
    dsimp only
    rw [if_neg (Nat.not_lt.mpr (g.length_ok valid).2)]
    exact ⟨(d.raw,liftSlots d.alt,d.ds,d.ex),
      assigned (more:=fun _ => axes s g cap) valid axesHit spell,rfl⟩
  have pos : (Make.roles g.roster g.p g.allowed true other).size ≠ 0 := by
    obtain ⟨_,hi,_⟩ := ((Make.roles g.roster g.p g.allowed true other).exact _).mp ready
    omega
  unfold Make.branch
  dsimp only
  split
  · rename_i eq;exact False.elim (pos (beq_iff_eq.mp eq))
  exact ⟨((d.roles g,d.ds,d.ex),d.dates,d.ns),prod_iff.mpr ⟨ready,order⟩,rfl⟩

end Joint.Fourth.Arrange
