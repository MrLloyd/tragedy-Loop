import Protagonist.ModuleLivingGrid

/-! 每个已达原始状态，公开盘面中的位置键、区域及生死完全对应实发盘差。
    跟随未完成时区域使用 settledLoc，所有时点的人物集合仍取 loc。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Deal Rule.Space.Safety Rule.Event.Evidence Joint.Plot Origin
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

theorem Sites.initial {j first}
    (init : Flow.beginGame Round.program Round.extra j = .ok first) : Sites first.now {} := by
  have loc : first.now.lookup "loc" = some (.many .seq locT []) :=
    initial_field init (by decide) (by decide +kernel) rfl
  have settled : first.now.lookup "settledLoc" = some (.many .seq locT []) :=
    initial_field init (by decide) (by decide +kernel) rfl
  have dead : first.now.lookup "dead" = some (.many .seq Casting.cardT []) :=
    initial_field init (by decide) (by decide +kernel) rfl
  refine ⟨?_,List.nodup_nil,?_,List.nodup_nil⟩
  all_goals simp [ShownAt,Plot.shown,Invariant.items,loc,settled,dead]

theorem Sites.after {j first s t l a}
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (reach : Reach Round.program first s) (edge : Rule.Machine.step Round.program s l = .ok t)
    (seat : a ∈ who) (safe : Intact first) (old : Sites s.now (Received s a)) :
    Sites t.now (Received t a) := by
  obtain ⟨n,norm,lab,ran⟩ := edge_iff.mp edge
  obtain ⟨ms,sent,_⟩ := EffectSupport.delta ran
  obtain ⟨_,_,_,_,post,_,h⟩ := from_step init reach norm lab sent
  obtain ⟨x,y,k,pre,tail,before,after,keys,q1,q2,eq⟩ := displayed h init reach a
  have next : post.now = t.now := (congrArg State.now (h.recorded ran)).symm
  have moved : visible t a = visible s a ++ col a ms := by
    rw [h.recorded ran,visible_record];rfl
  have left := posted_display init reach (by decide) before h.frozen.2.2.1
  have right := posted_display init (Reach.extend reach edge) (by decide) after next
  have updated := old.step left right keys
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

theorem Sites.reachable {j first s a}
    (init : Flow.beginGame Round.program Round.extra j = .ok first) (reach : Reach Round.program first s)
    (seat : a ∈ who) (safe : Intact first) : Sites s.now (Received s a) := by
  induction reach with
  | initial =>
    have empty : visible first a = [] := by simp [visible,(Finale.initial_control init).1]
    rw [Received,empty]
    exact Sites.initial init
  | extend prev last ih => exact ih.after init prev last seat safe

theorem Sites.living {r p} (h : Sites r p) (a : String) :
    a ∈ p.living ↔ V.key "卡" a ∉ Invariant.items r "dead" ∧
      ∃ z ∈ "远方" :: Make.boards, ShownAt r a z := by
  simp only [Panel.living,Panel.live,List.mem_filter,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,h.dead,Panel.zone]
  constructor
  · rintro ⟨m,alive,board⟩
    have nonempty : p.places.lookup a ≠ none := by
      intro e
      obtain ⟨⟨x,z⟩,mem,eq⟩ := List.mem_map.mp m
      cases eq
      exact (bne_iff_ne.mp (List.lookup_eq_none_iff.mp e _ mem)) rfl
    cases found : p.places.lookup a with
    | none => contradiction
    | some z => exact ⟨alive,z,by simpa [found] using board,(h.places _ _).mp found⟩
  · rintro ⟨alive,z,board,here⟩
    have read := (h.places _ _).mpr here
    obtain ⟨xs,ys,eq,_⟩ := List.lookup_eq_some_iff.mp read
    exact ⟨List.mem_map.mpr ⟨(a,z),by simp [eq],rfl⟩,alive,by simpa [read] using board⟩

end Joint.ModuleSupport.Delta
