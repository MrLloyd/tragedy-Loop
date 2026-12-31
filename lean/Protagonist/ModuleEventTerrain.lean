import Protagonist.ModuleEventEnvelope

/-! F4 公开领地的单向可靠性。开局可隐去未变化的领地，
    仅在实际了解其值时反查 G8 的侦探原点。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Deal Rule.Deal.Evidence
  Rule.Event.Evidence Joint.Plot Origin
set_option maxRecDepth 24000
set_option maxHeartbeats 2300000

def Land (r : Row) (p : Panel) : Prop := ∀ z, p.territory = some z →
  z ∈ boardNames ∧ r.lookup "territory" = some (.just (.key "区域" z))

theorem aside_land (p : Panel) (r : Coord) (other : r.take 1 ≠ ["领地"]) :
    (p.write r).territory = p.territory := by
  refine cases_panel p r (fun row t => row.take 1 ≠ ["领地"] → t.territory = p.territory)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ other
  all_goals intros;intro away;first | rfl | skip
  · exact False.elim (away rfl)
  · rw [card_effect]; dsimp only; split <;> rfl

theorem land_value {snap w xs} (avail : w ≠ Rule.View.past)
    (display : Display snap w xs) (full : Rule.Space.Safety.Covers Round.program.schema (side snap w)) :
    ∃ z, value xs ["领地"] = [z] := by
  rcases value_mem xs ["领地"] ["撤下"] with empty|found
  · exact ⟨_,empty⟩
  obtain ⟨z,_,eq⟩ := (area_cells avail display full ["领地"] _ rfl).mp found
  exact ⟨_,(Prod.mk.inj eq).2⟩

theorem Land.step {r t p xs ys ks} (old : Land r p)
    (left : GridAt r xs) (right : GridAt t ys)
    (keys : ∀ k, k ∈ ks ↔ k ∈ (xs ++ ys).map Prod.fst)
    (single : ∃ z, value ys ["领地"] = [z]) :
    Land t ((changedRows xs ys ks).foldl Panel.write p) := by
  refine write_cell keys (key:=["领地"]) (tag:="领地") rfl (by decide) (by decide)
    left.area right.area (Land t) ?_ ?_ p ?_
  · intro b row other kept z member
    rw [aside_land b row other] at member
    exact kept _ member
  · obtain ⟨z,read⟩ := single
    intro b name
    rw [report,read]
    change (if Make.boards.contains z then some z else none) = some name → _
    split
    · rename_i inSet
      intro eq;cases eq
      have listed : z ∈ boardNames := List.contains_iff_mem.mp inSet
      exact ⟨listed,(right.land _ listed).mp read⟩
    · intro bad;cases bad
  · intro same z member
    obtain ⟨listed,whereAt⟩ := old z member
    exact ⟨listed,(right.land _ listed).mp (same.symm.trans ((left.land _ listed).mpr whereAt))⟩

theorem Land.after {j first s t l a}
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (reach : Reach Round.program first s) (edge : Rule.Machine.step Round.program s l = .ok t)
    (seat : a ∈ who) (safe : Intact first) (old : Land s.now (Received s a)) :
    Land t.now (Received t a) := by
  obtain ⟨n,norm,lab,ran⟩ := edge_iff.mp edge
  obtain ⟨ms,sent,_⟩ := EffectSupport.delta ran
  obtain ⟨_,_,_,_,post,_,h⟩ := from_step init reach norm lab sent
  obtain ⟨x,y,k,pre,tail,before,after,keys,q1,q2,eq⟩ := displayed h init reach a
  have next : post.now = t.now := (congrArg State.now (h.recorded ran)).symm
  have moved : visible t a = visible s a ++ col a ms := by
    rw [h.recorded ran,visible_record];rfl
  have left := grid_actual init reach (by decide) before h.frozen.2.2.1
  have right := grid_actual init (Reach.extend reach edge) (by decide) after next
  have full : Rule.Space.Safety.Covers Round.program.schema post.now :=
    next.symm ▸ (Invariant.reachable_layout init (Reach.extend reach edge)).1.1
  have updated := old.step left right keys (land_value (by decide) after full)
  have cx := safe reach norm lab h _ _ (by decide) before
  have cy := safe reach norm lab h _ _ (by decide) after
  rw [Received,moved,List.foldl_append,eq]
  rcases report_shape seat (plain_intact keys cx cy) with ⟨nil,none⟩|⟨args,one,rows⟩
  · rw [nil,List.append_nil,List.foldl_append,q1.fold,q2.fold]
    rw [none] at updated
    exact updated
  · rw [one,List.append_assoc,List.singleton_append,List.foldl_append,q1.fold,List.foldl_cons,q2.fold]
    rw [← rows] at updated
    exact updated

theorem Land.reachable {j first s a}
    (init : Flow.beginGame Round.program Round.extra j = .ok first) (reach : Reach Round.program first s)
    (seat : a ∈ who) (safe : Intact first) : Land s.now (Received s a) := by
  induction reach with
  | initial =>
    have empty : visible first a = [] := by simp [visible,(Finale.initial_control init).1]
    rw [Received,empty]
    intro _ bad;cases bad
  | extend prev last ih => exact ih.after init prev last seat safe

end Joint.ModuleSupport.Delta
