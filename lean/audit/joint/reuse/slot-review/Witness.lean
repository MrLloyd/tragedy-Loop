import Protagonist.SlotSupport

namespace SlotWitness
open Joint Joint.Support

def marked (d : Domain) (u : String → String) :=
  d.filter fun x => x.2 == u x.1

theorem pairSupports {d : Domain} {u : String → String} {a b label : String}
    {rs : List Domain} (ha : (a,u a) ∈ d) (hb : (b,u b) ∈ d)
    (row : [(a,u a),(b,u b)] ∈ rs) :
    Models (marked d u) ⟨label,[a,b],rs⟩ := by
  rintro ⟨k,y⟩ h hv
  have hy : y = u k := by simpa using (List.mem_filter.mp h).2
  subst y
  refine ⟨_,row,?_,?_⟩
  · change k ∈ [a,b] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> simp
  · simp [List.cons_subset,marked,ha,hb]

/-- 每条线索选一个来源，全部线索共用同一个赋值。 -/
theorem keeps (people : List String) (gs : List Gain) (u : String → String)
    (member : u master ∈ people)
    (locality : ∀ p ∈ gs.zipIdx, u (originVar p.2) = "流言" ∨
      (u (originVar p.2) = "同区" ∧ u master ∈ p.1.here))
    (quota : ∀ p ∈ gs.zipIdx, ∀ q ∈ gs.zipIdx, p.2 < q.2 → q.1.cycle = p.1.cycle →
      u (originVar p.2) = "流言" → u (originVar q.2) ≠ "流言") :
    let (b,rs) := networkFormula people gs
    (master,u master) ∈ (propagate rs b).domain := by
  let d := (networkFormula people gs).1.domain
  have hm : (master,u master) ∈ d :=
    List.mem_append_left _ (List.mem_map.mpr ⟨_,member,rfl⟩)
  have atIndex : ∀ p ∈ gs.zipIdx, (originVar p.2,u (originVar p.2)) ∈ d := by
    intro p hp
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨p,hp,?_⟩
    rcases locality p hp with e | ⟨e,_⟩ <;> simp [e]
  have ok : ∀ r ∈ (networkFormula people gs).2, Models (marked d u) r := by
    intro r hr
    simp only [networkFormula,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_filterMap] at hr
    rcases hr with ⟨p,hp,rfl⟩ | ⟨p,hp,q,hq,h⟩
    · apply pairSupports hm (atIndex p hp)
      apply List.mem_flatMap.mpr
      refine ⟨_,member,List.mem_map.mpr ⟨u (originVar p.2),?_,rfl⟩⟩
      rcases locality p hp with e | ⟨e,here⟩
      · split <;> simp [e]
      · simp [here,e]
    · dsimp only at h
      split at h <;> simp at h
      rename_i cond
      subst r
      apply pairSupports (atIndex p hp) (atIndex q hq)
      simp at cond
      have no := quota p hp q hq cond.1 cond.2
      rcases locality p hp with ep | ⟨ep,_⟩ <;>
        rcases locality q hq with eq | ⟨eq,_⟩
      · exact (no ep eq).elim
      all_goals simp [ep,eq]
  have sub : marked d u ⊆ d := List.filter_sublist.subset
  exact (propagate_iff ok (networkFormula people gs).1).mpr sub
    (show (master,u master) ∈ marked d u by simp [marked,hm])

#print axioms pairSupports
#print axioms keeps
end SlotWitness
