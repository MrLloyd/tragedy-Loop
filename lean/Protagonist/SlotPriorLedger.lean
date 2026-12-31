import Protagonist.SlotPriorRise

/-! 同一原史上的 R6 额度。每个主谋不在本区的旧观察都已在正式账上记为流言，
    跨日不清，同轮下一次绝不可能再有异区观察。 -/
namespace Joint.SlotPrior
open Support Rule Rule.Machine Rule.Deal Rule.Space.Cost Rule.Space.Safety
  Rule.Progress ModuleSupport.Delta
set_option maxRecDepth 28000
set_option maxHeartbeats 2600000

structure Setup (first : State) (p : Plot.Choice) (a : String) : Prop where
  holder : p.holders = [a]
  ordinary : a ≠ "大人物" ∧ a ≠ "UP主"
  land : Plot.FirstLand p first
  selection : ∀ s, Reach Round.program first s → Plot.FSCore s.now
  roles : ∀ s, Reach Round.program first s → s.pc = pcAt "五任意" → Plot.AssignmentAt p (view 0 s)

variable {j : Lean.Json} {first s t : State} {l : Label} {a seat : String}
    {p : Plot.Choice} {g : Gain}

theorem Report.commit (h : Report s t seat g) (before : Accurate s.now (seen s seat))
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (safe : Intact first) (watch : seat ∈ who) (setup : Setup first p a)
    (prev : Reach Round.program first s) (edge : step Round.program s l = .ok t)
    (miss : a ∉ g.here) :
    ¬ Plot.book s (loopN s) 0 .rumour ∧ Plot.book t (loopN s) 0 .rumour := by
  obtain ⟨phase,board,_,here,change⟩ := h
  have fs := setup.selection _ prev
  have rise := change.rises verified init prev edge fs phase board
  have pc := rise.exclusive verified init prev edge fs phase board
  obtain ⟨_,_,_,_,e⟩ := transit verified init prev edge
  have full := (Invariant.reachable_layout init prev).1
  obtain ⟨_,read,added⟩ := rise.pending e full pc
  have report := Plot.Aligned.reachable init safe watch setup.land prev
  have sites := report.sites verified init prev pc
  let prior := (Plot.archive s seat).publicState
  let point : Plot.Gain := ⟨0,{prior with live := (seen s seat).live},g.area,0⟩
  have display : Plot.VisibleSites p point.prior s.now := by
    refine ⟨?_,sites.attached,sites.territory⟩
    intro x z pos alive _
    refine before.live x z ?_ alive
    have cleared : Invariant.items s.now "settledLoc" = [] := by
      rw [Invariant.items,Plot.loc_at_commit verified init prev pc]
    simpa only [Plot.ShownAt,Plot.shown,cleared,List.isEmpty_nil,if_true] using pos
  obtain ⟨key,mark,auth⟩ := Plot.pending_authorized (g:=point)
    verified init prev pc fs.1 report.clock.2.1 phase board read added display setup.roles
  cases key with
  | rumour =>
    exact ⟨Plot.book_fresh pc (by decide) (Plot.pending_unspent verified init prev pc mark),
      Plot.booked e full pc mark⟩
  | master x =>
    obtain ⟨actor,hit⟩ := auth
    rw [setup.holder,List.mem_singleton] at actor
    subst x
    obtain ⟨notBig,notUp⟩ := setup.ordinary
    obtain ⟨area,whereAt,way⟩ := Plot.origins_iff.mp hit
    have direct : area = g.area := way.resolve_right (by
      rintro (⟨bad,_⟩|⟨bad,_⟩)
      · exact notBig bad
      · exact notUp bad)
    change (seen s seat).live.lookup a = some area at whereAt
    obtain ⟨left,right,pos,_⟩ := List.lookup_eq_some_iff.mp whereAt
    exact False.elim (miss (by
      rw [here]
      exact List.mem_map.mpr ⟨(a,area),List.mem_filter.mpr
        ⟨by rw [pos]; simp,beq_iff_eq.mpr direct⟩,rfl⟩))

def Posted (s : State) (seat a : String) := ∀ g ∈ (seen s seat).gains, a ∉ g.here →
    ∀ n : Nat, g.cycle = toString n → Plot.book s n 0 .rumour

theorem ledger (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (safe : Intact first) (watch : seat ∈ who) (setup : Setup first p a)
    (reach : Reach Round.program first t) :
    Accurate t.now (seen t seat) ∧ Pairs a (seen t seat).gains ∧ Posted t seat a := by
  induction reach with
  | initial =>
    obtain ⟨e,m⟩ := start (a:=seat) init
    simp [Posted,Pairs,e,m]
  | @extend s t l prev edge ih =>
    obtain ⟨before,both,earlier⟩ := ih
    obtain ⟨current,gs,update,once,all⟩ := stage init safe watch prev edge before
    obtain ⟨_,_,_,_,act⟩ := transit verified init prev edge
    have full := (Invariant.reachable_layout init prev).1
    have book := Plot.book_step act full
    have fs := setup.selection _ prev
    obtain ⟨_,_,_,time⟩ := covers_time full.1
    have single : ∀ g ∈ gs, ∀ h ∈ gs, g.area = h.area := by
      intro g mg h mh
      obtain ⟨phase,board,_,_,a⟩ := all g mg
      obtain ⟨_,board',_,_,b⟩ := all h mh
      exact (a.rises verified init prev edge fs phase board).unique
        (b.rises verified init prev edge fs phase board') verified init prev edge fs phase
        time.2.1 board board'
    refine ⟨current,?_,?_⟩
    · rw [update,Pairs,List.pairwise_append]
      refine ⟨both,?_,?_⟩
      · cases gs with
        | nil => simp
        | cons x tail =>
          cases tail with
          | nil => simp
          | cons y ys =>
            have eq := single x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            exact False.elim ((List.nodup_cons.mp once).1 (by simp [eq]))
      · intro g mg h mh same
        by_cases present : a ∈ g.here
        · exact .inl present
        right
        apply Classical.byContradiction; intro miss
        have use := Report.commit (all h mh) before verified init safe watch setup prev edge miss
        exact use.1 (earlier _ mg present _ (same.symm.trans (all h mh).2.2.1))
    · intro g m miss n eq
      rw [update] at m
      rcases List.mem_append.mp m with old|now
      · exact book _ _ _ (earlier _ old miss _ eq)
      have atSite := all g now
      have paid := (Report.commit atSite before verified init safe watch setup prev edge miss).2
      have same := congrArg String.toNat? (eq.symm.trans atSite.2.2.1)
      rw [ModuleSupport.decimal_index,ModuleSupport.decimal_index] at same
      exact (Option.some.inj same).symm ▸ paid

end Joint.SlotPrior
