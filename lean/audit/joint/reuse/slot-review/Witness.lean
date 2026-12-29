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
    · split at h <;> simp at h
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

theorem inferred (q : Query) (u : String → String)
    (member : u master ∈ ((q.seed.board.map Prod.fst) ++ ["神灵","转校生"]).eraseDups)
    (locality : ∀ p ∈ (gainsOf q).zipIdx, u (originVar p.2) = "流言" ∨
      (u (originVar p.2) = "同区" ∧ u master ∈ p.1.here))
    (quota : ∀ p ∈ (gainsOf q).zipIdx, ∀ t ∈ (gainsOf q).zipIdx,
      p.2 < t.2 → t.1.cycle = p.1.cycle →
      u (originVar p.2) = "流言" → u (originVar t.2) ≠ "流言") :
    (master,u master) ∈ (inference q).domain := by
  rw [inference_eq]
  exact keeps _ _ u member locality quota

#print axioms inferred
#print axioms pairSupports
#print axioms keeps
end SlotWitness



namespace SlotWitness
open Joint Joint.SlotRelation Joint.Support Lean Rule

/-- 同一输入上的拒绝和旁路。故意不给查询，不作为真史。 -/
def denial : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "audit/joint/fixtures/same.json"))
  let c ← IO.ofExcept (j.getObjVal? "config")
  let cards ← IO.ofExcept (c.getObjValAs? (Array Json) "roster")
  let w := c.compress
  let veto : AllowSlot := fun y x a f _ =>
    !(y == "FS.R3" && x == ["FS.R6"] && a == "大小姐" && f == master)
  let (g,xs) ← IO.ofExcept (fromRaw w veto)
  let fixed := Choice.fixed g (some xs)
  let p : Path := ⟨"F",[0],w,fixed⟩
  let u := {p with source := "U"}
  unless g.possible && !g.exactTest xs && !p.effective.test && u.effective.test do
    throw (IO.userError "单边拒绝与全域旁路")
  let .unknown := checked w veto | throw (IO.userError "拒绝应未知")
  for name in ["医生","临时工？"] do
    let bad := c.setObjVal! "roster" (.arr (cards.set! 0 (cards[0]!.setObjVal! "name" (.str name))))
    let .error _ := fromRaw bad.compress allowAll | throw (IO.userError name)
    let .unknown := checked bad.compress allowAll | throw (IO.userError name)
  let blank := Slot.mk "平民" (some "主谋") []
  unless filled [civilian,blank] == [blank] do throw (IO.userError "背面不能拆开")
  IO.println "单边否决、未知、U、重名、衍生卡、背面通过"

#eval denial
end SlotWitness
