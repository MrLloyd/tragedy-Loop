import Rules.FriendlyProgressAnyGraph
namespace Rule.Friendly.Evidence.Phase
open Space Safety Cost Machine Casting Round Agree
set_option maxRecDepth 5500
set_option maxHeartbeats 650000

theorem starts_yes {lib snap env h g} (before : starts h g = true)
    (yes : eval lib snap env g = .ok (.b true)) :
    eval lib snap env h = .ok (.b true) := by
  unfold starts at before
  split at before
  · rename_i x y
    have eq := sameE_eq before
    subst x
    exact (and_yes (x := h) (y := y) yes).1
  · cases before

theorem ends_yes {lib snap env h g} (after : ends h g = true)
    (yes : eval lib snap env g = .ok (.b true)) :
    eval lib snap env h = .ok (.b true) := by
  unfold ends at after
  split at after
  · rename_i x y
    have eq := sameE_eq after
    subst y
    exact (and_yes (x := x) (y := h) yes).2
  · cases after

theorem fixed {s n l u k} (run : execute program s n l = .ok u)
    (test : keeps n.node k) : u.now.lookup k = s.now.lookup k := by
  apply untouched run
  simpa [keeps] using test

theorem retained {s n l u} (run : execute program s n l = .ok u)
    (test : keeps n.node "phase") (old : Accept s) : Accept u := by
  obtain ⟨x,m,haveX⟩ := old
  exact ⟨x,m,(fixed run test).trans haveX⟩

theorem starts_at {s n l u env k v} (run : execute program s n l = .ok u)
    (bound : bindValues n.binding l.values = .ok env)
    (w : containsWrite n.node.effect.patch k (.lit v)) :
    u.now.lookup k = some v := by
  obtain ⟨_,_,_,_,_,e,r⟩ := commit_lookup run bound (containsWrite_mem w)
  rw [eval.eq_1] at e
  cases e
  exact r

theorem hidden_lookup {σ pt k} (h : grant σ pt .now k = none) (r : Row) :
    (visibleRow σ pt .now r).lookup k = none := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨j,v⟩
    by_cases same : k = j
    · subst j
      rwa [hide xs v h]
    · simp only [visibleRow,List.filter_cons]
      split
      · rw [List.lookup_cons,show (k == j) = false from by simp [same]]
        exact ih
      · exact ih

theorem lifted {σ pt k x y} (fixed : List.lookup k x = List.lookup k y) :
    (visibleRow σ pt .now x).lookup k = (visibleRow σ pt .now y).lookup k := by
  cases e : grant σ pt .now k with
  | none => rw [hidden_lookup e,hidden_lookup e]
  | some t => rw [visible_lookup e,visible_lookup e,fixed]

theorem stage_value {s u n l env x} (run : execute program s n l = .ok u)
    (bound : bindValues n.binding l.values = .ok env)
    (pre : ready n.node)
    (w : containsWrite n.node.effect.patch "phase" x) :
    ∃ mid value, eval program.library mid (env ++ n.env) x = .ok value ∧
      u.now.lookup "phase" = some value ∧ mid.now.lookup "phase" = s.now.lookup "phase" ∧
      ∀ k, k ≠ "finaleRecords" → mid.now.lookup k = (atPoint s n.node.point).now.lookup k := by
  obtain ⟨before,t,v,rows,inst,e,lookup⟩ := commit_lookup run bound (containsWrite_mem w)
  obtain ⟨names,ok⟩ := Bool.and_eq_true _ _ |>.mp pre
  have untouchedPre : ∀ k, k ≠ "finaleRecords" → t.now.lookup k = s.now.lookup k := by
    intro k ne
    apply (install_frame inst).2.2 k
    left
    rw [writes_names (p := program) (n := n.node) (s := snapshot s) (env := env ++ n.env) rows]
    intro h
    obtain ⟨a,here,rfl⟩ := List.mem_map.mp h
    exact ne (eq_of_beq (List.all_eq_true.mp names a here))
  obtain ⟨_,visible⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨_,v,e,lookup,(visible_lookup visible t.now).trans (untouchedPre _ (by decide)),
    fun k neq => lifted (untouchedPre k neq)⟩

theorem keep_value {s u : State} {mid lib env v} (good : Accept s)
    (e : eval lib mid env (f "phase") = .ok v)
    (actual : u.now.lookup "phase" = some v) (seen : mid.now.lookup "phase" = s.now.lookup "phase") :
    Accept u := by
  obtain ⟨x,m,a⟩ := good
  rw [f,eval.eq_3,readAt] at e
  exact ⟨x,m,actual.trans ((need_hit e).symm.trans (seen.trans a))⟩

theorem preserves {s u n l env g} (run : execute program s n l = .ok u)
    (bound : bindValues n.binding l.values = .ok env)
    (taken : eval program.library (atPoint s n.node.point) (env ++ n.env) g = .ok (.b true))
    (h : within n.node g) (good : Accept s) : Accept u := by
  simp only [within,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with keep|⟨ready,(w|⟨w,first⟩)|⟨w,first⟩⟩
  · exact retained run keep good
  · obtain ⟨mid,v,e,a,seen,_⟩ := stage_value run bound ready w
    rw [onEnd,eval.eq_6] at e
    obtain ⟨_,_,e⟩ := ok_bind e
    split at e <;> try contradiction
    split at e
    · rw [txt,E.key,eval.eq_1] at e
      cases e
      exact ⟨"6",by decide,a⟩
    · exact keep_value good e a seen
  · obtain ⟨mid,v,e,a,seen,_⟩ := stage_value run bound ready w
    have notEnd := unnot (starts_yes first taken)
    have transfer : eval program.library mid (env ++ n.env) Friendly.isEnd = .ok (.b false) := by
      simpa only [Friendly.isEnd,Flow.x,E.first,E.eq,txt,E.key,Casting.v,eval.eq_5,eval.eq_4,
        eval.eq_2,eval.eq_1,Bool.not_true] using notEnd
    rw [Friendly.sixPhase,Death.eval_cond transfer] at e
    exact keep_value good e a seen
  · obtain ⟨mid,v,e,a,seen,agree⟩ := stage_value run bound ready w
    obtain ⟨emptyWin,noDemand⟩ := and_yes (x := empty win) (y := no Stock.anyDemand)
      (starts_yes first taken)
    have sameWin : eval program.library mid (env ++ n.env) win =
        eval program.library (atPoint s n.node.point) (env ++ n.env) win :=
      Progress.frame_read _ agree
    have sameDem := agree "demands" (by decide)
    have winner : eval program.library mid (env ++ n.env) (empty win) = .ok (.b true) := by
      simp only [empty,E.size,E.eq,E.n,eval.eq_1,eval.eq_4,eval.eq_5,sameWin] at emptyWin ⊢
      exact emptyWin
    have demand : eval program.library mid (env ++ n.env) Stock.anyDemand = .ok (.b false) := by
      have old := unnot noDemand
      simp only [Stock.anyDemand,empty,E.size,E.eq,E.n,eval.eq_1,no,f,eval.eq_3,eval.eq_4,eval.eq_5,readAt,
        sameDem] at old ⊢
      exact old
    rw [tailValue,Death.eval_cond winner,if_pos rfl,Death.eval_cond demand] at e
    exact keep_value good e a seen

theorem send {s u n l env g dst} (run : execute program s n l = .ok u)
    (bound : bindValues n.binding l.values = .ok env)
    (taken : eval program.library (atPoint s n.node.point) (env ++ n.env) g = .ok (.b true))
    {src} (h : check n.node g src dst) (source : Valid s src) : Valid u dst := by
  cases dst with
  | outside => exact trivial
  | shared =>
    cases src with
    | outside => exact .inr (starts_at run bound h)
    | inside => exact .inl (retained run h source)
    | shared =>
      obtain ⟨p,c⟩ := Bool.and_eq_true _ _ |>.mp h
      exact source.imp (retained run p) (fun x => (fixed run c).trans x)
  | inside =>
    cases src with
    | outside =>
      rcases Bool.or_eq_true _ _ |>.mp h with a|b
      · exact ⟨"5",by decide,starts_at run bound a⟩
      · exact ⟨"9",by decide,starts_at run bound b⟩
    | inside => exact preserves run bound taken h source
    | shared =>
      simp only [check,Bool.and_eq_true] at h
      obtain ⟨⟨p,called⟩,vis⟩ := h
      rcases source with good|off
      · exact retained run p good
      · have yes := ends_yes called taken
        obtain ⟨_,visible⟩ := Option.isSome_iff_exists.mp vis
        have read : (atPoint s n.node.point).now.lookup "called" = s.now.lookup "called" :=
          visible_lookup visible _
        rw [Rule.Event.called,f,eval.eq_3,readAt,read,off] at yes
        cases yes

theorem phase_between {s u l k} (edge : step program s l = .ok u)
    (pc : u.pc = pcAt k) (prior : ∀ i, s.pc = pcAt i → Valid s (zone i))
    (live : ∃ i, s.pc = pcAt i) : Valid u (zone k) := by
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
  obtain ⟨f,atPc,mem,key,_⟩ := normalized_offer norm
  obtain ⟨i,h⟩ := live
  have h' := prior i h
  rw [atPc] at h
  simp only [pcAt,Control.Cursor.live.injEq,Control.Work.run.injEq] at h
  have origin : Valid s (zone n.node.key) := by rw [key,h.1]; exact h'
  obtain ⟨g,out,args,used,step,bound,taken⟩ := crossed run pc
  have checkedEdge : route n.node g (target out) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp checked n.node mem) (g,out) used
  simp only [reaches,Bool.or_eq_true,beq_iff_eq] at step
  rcases step with jump|nested
  · rw [jump] at checkedEdge
    exact send run bound taken checkedEdge origin
  · rw [nested] at checkedEdge
    cases checkedEdge

theorem holds {c first s} (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s) : ∀ k, s.pc = pcAt k → Valid s (zone k) := by
  induction reachable with
  | initial =>
    intro k pc
    rw [initial_pc init] at pc
    have equal : "首队长" = k := by cases pc; rfl
    subst k
    rw [show zone "首队长" = .outside by decide]
    exact trivial
  | @extend s u l prior edge ih =>
    intro k pc
    apply phase_between edge pc ih
    obtain ⟨n,norm,_⟩ := edge_iff.mp edge
    obtain ⟨f,active,_⟩ := normalized_offer norm
    exact (Finale.round_prefix init prior).2.resolve_right
      (by rintro ⟨a,b,h⟩; rw [active] at h; cases h)

theorem allowed {c first s} (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s) (pc : s.pc = pcAt "任意步尾") : Accept s :=
  holds init reachable _ pc
end Rule.Friendly.Evidence.Phase
