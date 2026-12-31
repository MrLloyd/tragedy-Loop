import Protagonist.ModuleGrid

/-! 对整步只拆一次发布顺序。所有席共用盘差的方向，选择数按席投影。 -/
namespace Joint.Receipt
open Rule Rule.Machine ModuleSupport.Origin ModuleSupport.Delta
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

private def tags (a : String) (ms : List Message) :=
  (((project a ms).map canon).map Prod.fst).filter (fun k => k == "盘面" || k == "选择")

private theorem join_tags (a : String) (xs ys : List Message) :
    tags a (xs ++ ys) = tags a xs ++ tags a ys := by
  simp [tags,project]

private theorem join_count (a : String) (xs ys : List Message) :
    Action.arity a (xs ++ ys) = Action.arity a xs + Action.arity a ys := by
  simp [Action.arity,project]

private theorem quiet_tags (a : String) {ms : List Message} (quiet : Quiet ms) :
    tags a ms = List.replicate (Action.arity a ms) "选择" := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have no := quiet m List.mem_cons_self
    have tail := ih (fun _ h => quiet _ (List.mem_cons_of_mem _ h))
    simp only [tags,Action.arity,project,List.filter_cons] at tail ⊢
    split
    · simp only [List.map_cons,List.filter_cons,List.countP_cons,canon,no]
      by_cases yes : m.kind = "选择" <;> simp [no,yes,List.replicate_succ] at tail ⊢ <;> exact tail
    · exact tail

private theorem delta_tags (xs : Coord) (a : String) (seat : a ∈ who) :
    tags a (delivered xs) = List.replicate (if xs = [] then 0 else 1) "盘面" := by
  by_cases h : xs = []
  · rw [delivered,if_pos h,if_pos h]; rfl
  rw [delivered,if_neg h,if_neg h]
  simp only [tags,project,List.filter_cons,List.contains_iff_mem.mpr seat,↓reduceIte]
  rfl

theorem batch {j root s l u}
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (ran : step Round.program s l = .ok u) :
    ∃ ms, u.log = s.log ++ [⟨l,ms,u.now,u.pc⟩] ∧
      ∃ pre post : Nat, pre + post ≤ 1 ∧ ∀ a ∈ ModuleSupport.Delta.who,
        (((project a ms).map canon).map Prod.fst).filter (fun k => k == "盘面" || k == "选择") =
        List.replicate pre "盘面" ++ List.replicate (Action.arity a ms) "选择" ++
        List.replicate post "盘面" := by
  obtain ⟨n,norm,lab,ex⟩ := edge_iff.mp ran
  obtain ⟨ms,sent,r,pc,rfl⟩ := EffectSupport.delta ex
  obtain ⟨_,_,_,old,_,_,h⟩ := from_step init reach norm lab sent
  obtain ⟨d,ds,p,t,read,dec,hp,ht,eq⟩ := layout h.decoded h.publish h.published
  rw [Source.actual_view h.node] at read
  obtain ⟨xs,ys,ks,_,_,_,rfl⟩ := difference (current h init reach) read dec
  have silent : Quiet old := h.no_panels init reach
  have count (a : String) := (Action.published h.decoded h.publish h.published a).2
  let len := if stream xs ys ks = [] then 0 else 1
  have le : len ≤ 1 := by unfold len; split <;> decide
  refine ⟨ms,rfl,?_⟩
  rcases eq with eq|eq
  case' inl => refine ⟨0,len,by omega,?_⟩
  case' inr => refine ⟨len,0,by omega,?_⟩
  all_goals
    intro a seat
    have ar := count a
    rw [eq] at ar
    simp only [join_count] at ar
    have left : Action.arity a p = 0 := by omega
    have right : Action.arity a t = 0 := by omega
    change tags a ms = _
    rw [count a,eq]
    simp only [join_tags,quiet_tags a hp,quiet_tags a ht,quiet_tags a silent,
      left,right,delta_tags _ _ seat,List.replicate_zero,List.nil_append,List.append_nil,len]

end Joint.Receipt
