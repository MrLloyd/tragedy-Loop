import Protagonist.ModuleListed
import Protagonist.ModulePlacedKeys

/-! 任意观察行的旧、新两侧均有制作来源。未指定合法席名时，
    域外席永远收不到盘差，因此不会从空白盘产生任何实体。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine SlotRelation CastStage Joint.Plot Origin
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {root t u : State} {a : String} {r : Read}
  {v : Joint.View} {vs : Target} {ls : List Label}

theorem outside_col (a : String) (off : a ∉ who) (xs : Coord) :
    col a (delivered xs) = [] := by
  unfold delivered; split <;> simp [col,project,List.contains_iff_mem,off]

theorem outside_seat {j} (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (off : a ∉ who) :
    QuietMsgs (visible t a) := by
  induction reach with
  | initial => simp [QuietMsgs,visible,(Finale.initial_control init).1]
  | extend h edge ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,l,r,e⟩ := Delta.visible_step init h edge a
    rw [e,outside_col _ off,List.append_nil]
    intro m mem
    exact (List.mem_append.mp mem).elim (ih m)
      (fun h => (List.mem_append.mp h).elim (l m) (r m))

theorem unchanged_read {i xs p} (m : r ∈ records p i xs) (silent : r.kind ≠ "盘面") :
    r.post = r.prior := by
  obtain ⟨_,_,_,_,rfl⟩ := (records_iff _ _ _ _).mp m
  simp only [Read.kind] at silent
  simp [Panel.step,silent]

theorem actual_names (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (m : r ∈ records {} 0 (visible t a)) :
    ListedPanel g r.prior ∧ ListedPanel g r.post := by
  by_cases seat : a ∈ who
  · obtain ⟨x,y,n,l,ms,pre,norm,legal,ran,sent,mem,_⟩ :=
      (active_reads (Finale.initial_control init.1).1 reach _ _).mp m
    have next := Reach.extend pre (edge_iff.mpr ⟨n,norm,legal,ran⟩)
    have safe := intact_origin dec init
    have before := (Sites.reachable init.1 pre seat safe).listed dec init pre
    have after := (Sites.reachable init.1 next seat safe).listed dec init next
    by_cases kind : r.kind = "盘面"
    · have hit := seen_panel init.1 pre norm legal ran sent seat safe mem kind
      rw [hit.before,hit.after]
      exact ⟨before,after⟩
    · obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 pre norm legal sent
      rw [unchanged_read m kind,and_self]
      have time := received_time init.1 (Finale.initial_control init.1).1 pre seat safe
      rcases (step_clock init.1 pre norm legal h seat safe _ time).2 _ _ mem with old | new
      · rw [old]
        exact before
      · rw [new]
        rw [h.recorded ran,Received,visible_record,List.foldl_append] at after
        exact after
  · have quiet := outside_seat init.1 reach seat
    rw [unchanged_read m (no_panel quiet m),quiet_prior quiet m,and_self]
    simp [ListedPanel]

theorem observed_names (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (dec : Decoded s g cap i d) (h : Reads (observed t q v) r) :
    ListedPanel g r.prior ∧ ListedPanel g r.post :=
  actual_names dec init (replay_reach run)
    (authorized_reads cols hit (by rw [prepare_of_exact cols hit];exact h))

theorem observed_living (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (dec : Decoded s g cap i d) :
    ∀ e ∈ (observed t q v).events, ∀ u, InBatch e u →
      ∀ a ∈ u.prior.living, a ∈ g.names ∨ a = "临时工？" := by
  intro e mem u batch a live
  have used : Reads (observed t q v) u :=
    Or.inr ⟨e,List.mem_append_left _ (List.mem_append_left _ mem),Or.inr (Or.inl batch.1)⟩
  exact as_name ((observed_names cols init run hit dec used).1.active live)

theorem keep_from_row (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (m : q.header.m ≠ "FS") (dec : Decoded s g cap i d)
    (row : FullRow (observed t q v) s g d) :
    ObservationSupport g d (Session.observations q) :=
  keep_from_intact cols init run hit m dec (intact_origin dec init)
    (observed_living cols init run hit dec) row

end Joint.ModuleSupport.Delta
