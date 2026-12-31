import Protagonist.PlotIncident

/-! 对 Dusk.origins 的真实求值逐种回查。只要求已报出的活位、附着和
    领地对当前卡正确，不把初始未变化、从未单报的领地强定为公开盘格。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

structure VisibleSites (p : Choice) (panel : Public) (r : Row) : Prop where
  live : ∀ a z, V.pair (.key "卡" a) (.key "区域" z) ∈ Invariant.items r "loc" →
    V.key "卡" a ∉ Invariant.items r "dead" → z ∈ "远方" :: boardNames →
    panel.live.lookup a = some z
  attached : ∀ a ∈ characterNames, V.key "位置" a ∈ Invariant.items r "attached" →
    a ∈ panel.attached
  territory : ∀ z ∈ boardNames, r.lookup "territory" = some (.just (.key "区域" z)) →
    panel.territory.or p.territory = some z

theorem VisibleSites.same {p u r t} (h : VisibleSites p u r)
    (loc : t.lookup "loc" = r.lookup "loc") (dead : t.lookup "dead" = r.lookup "dead")
    (attached : t.lookup "attached" = r.lookup "attached")
    (zone : t.lookup "territory" = r.lookup "territory") : VisibleSites p u t := by
  constructor
  · simpa only [Invariant.items,loc,dead] using h.live
  · simpa only [Invariant.items,attached] using h.attached
  · simpa only [zone] using h.territory

theorem location_cell {lib s env name e a z}
    (away : Rule.Ledger.independent name e) (diff : ("命中." ++ name == name) = false)
    (read : eval lib s env e = .ok (.key "卡" a))
    (lookup : eval lib s env (Deal.lookup name (f "loc") e (area "候场")) = .ok (.key "区域" z))
    (listed : z ∈ "远方" :: boardNames) :
    V.pair (.key "卡" a) (.key "区域" z) ∈ Invariant.items s.now "loc" := by
  rw [Deal.lookup,eval.eq_8] at lookup
  obtain ⟨_,rows,rest⟩ := ok_bind lookup
  split at rest <;> try contradiction
  obtain ⟨_,ini,fold⟩ := ok_bind rest
  rw [area,E.key,eval.eq_1] at ini
  cases ini
  rw [f,eval.eq_3,readAt] at rows
  rw [Invariant.items,need_hit rows]
  let P := fun x => x = V.key "区域" "候场" ∨ V.pair (.key "卡" a) x ∈ Invariant.items s.now "loc"
  have found := Agree.accumulates P (Or.inl rfl) fold
  have valid : P (.key "区域" z) := by
    apply found
    intro old x new hx past branch
    rcases or_cond branch with ⟨test,take⟩|⟨_,keep⟩
    · obtain ⟨_,first,other⟩ := equal_values test
      rw [Rule.Ledger.unaffected away read] at other
      cases other
      simp only [E.first,E.second,v,eval.eq_4,eval.eq_2,List.lookup_cons,beq_self_eq_true,
        if_true,need,Bind.bind,Except.bind] at first take
      cases x <;> try contradiction
      cases first
      cases take
      right
      rw [Invariant.items,need_hit rows]
      exact hx
    · simp only [v,eval.eq_2,List.lookup_cons,diff,beq_self_eq_true,if_true,
        Bool.false_eq_true,if_false,need,Except.ok.injEq] at keep
      cases keep
      exact past
  rcases valid with bad|good
  · have eq := (V.key.inj bad).2
    subst z
    exact False.elim ((by decide : "候场" ∉ "远方" :: boardNames) listed)
  · rw [Invariant.items,need_hit rows] at good
    exact good

theorem live_report {p panel s env persons a} (sites : VisibleSites p panel s.now)
    (run : eval actLib s env live = .ok persons) (hit : Has (.key "卡" a) persons) :
    V.key "卡" a ∉ Invariant.items s.now "dead" ∧ ∃ z, panel.live.lookup a = some z := by
  rw [live,unit_call live_link] at run
  obtain ⟨_,_,_,_,guard⟩ := Agree.kept run hit
  obtain ⟨neg,whereAt⟩ := checked_both guard
  rw [no,eval.eq_4] at neg
  obtain ⟨b,read,result⟩ := ok_bind neg
  cases b <;> try contradiction
  rename_i flag
  cases flag <;> cases result
  obtain ⟨dead,rows,missing⟩ := member_trace (by rw [v,eval.eq_2];rfl :
    eval _ _ _ (v "验在场") = .ok (.key "卡" a)) read
  rw [f,eval.eq_3,readAt] at rows
  have alive : V.key "卡" a ∉ Invariant.items s.now "dead" := by
    rw [Invariant.items,need_hit rows]
    cases dead <;> first | exact List.not_mem_nil | exact fun h => Bool.false_ne_true (missing.mp ⟨_,_,_,rfl,h⟩)
  rw [E.has,eval.eq_5,klist,eval.eq_1] at whereAt
  obtain ⟨_,got,whereAt⟩ := ok_bind whereAt
  cases got
  obtain ⟨_,position,accepted⟩ := ok_bind whereAt
  rw [Binary.apply] at accepted
  obtain ⟨z,listed,rfl⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (V.b.inj (Except.ok.inj accepted)))
  have place := location_cell (a:=a) (e:=v "验在场") (by decide) (by decide)
    (by rw [v,eval.eq_2];rfl) position listed
  exact ⟨alive,z,sites.live a z place alive listed⟩

theorem direct_site {lib s env e a z p panel}
    (free : Rule.Ledger.independent "实区" e) (actor : eval lib s env e = .ok (.key "卡" a))
    (site : eval lib s env (atArea e) = .ok (.key "区域" z))
    (sites : VisibleSites p panel s.now)
    (alive : V.key "卡" a ∉ Invariant.items s.now "dead")
    (onBoard : z ∈ boardNames) : panel.live.lookup a = some z :=
  sites.live a z (location_cell free (by decide) actor site
    (List.mem_cons_of_mem _ onBoard)) alive (List.mem_cons_of_mem _ onBoard)

theorem Origin.reach {s a g p}
    (origin : Origin s a g.area) (scope : Rule.Ledger.Scope s.now)
    (sites : VisibleSites p g.prior s.now) (ok : g.area ∈ boardNames) :
    canReach p g a = true := by
  obtain ⟨env,w,u,persons,places,liveRun,inLive,run,seen,_⟩ := origin
  obtain ⟨alive,home,actual⟩ := live_report sites liveRun inLive
  refine origins_iff.mpr ⟨home,actual,?_⟩
  obtain ⟨_,run,seen⟩ := Rule.Source.cast_mem run seen
  obtain ⟨_,run,seen⟩ := Rule.Source.cast_mem run seen
  rcases Agree.from_cat run seen with ⟨_,one,found⟩ | ⟨_,other,found⟩
  · have atHome := direct_site (e:=v "操作者") (by decide) (by rw [v,eval.eq_2];rfl)
      (Agree.one_run one found) sites alive ok
    exact Or.inl (Option.some.inj (actual.symm.trans atHome))
  rcases or_cond other with ⟨boss,extra⟩|⟨_,more⟩
  · have equal := Agree.one_run extra found
    rw [Casting.get,eval.eq_5] at equal
    obtain ⟨territory,read,r⟩ := ok_bind equal
    obtain ⟨other,fallback,r⟩ := ok_bind r
    cases territory <;> try contradiction
    · cases r
      have atHome := direct_site (e:=v "操作者") (by decide) (by rw [v,eval.eq_2];rfl)
        fallback sites alive ok
      exact Or.inl (Option.some.inj (actual.symm.trans atHome))
    · cases r
      rw [f,eval.eq_3,readAt] at read
      refine Or.inr (Or.inl ⟨?_,sites.territory _ ok (need_hit read)⟩)
      simpa [E.eq,eval.eq_5,v,eval.eq_2,List.lookup_cons,need,card,E.key,eval.eq_1,
        Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply] using boss
  rcases or_cond more with ⟨up,items⟩|⟨_,none⟩
  · obtain ⟨_,person,_,_,kept,hit,one,whereAt⟩ := flat_member items found
    obtain ⟨_,_,raw,inPlay,attached⟩ := Agree.kept kept hit
    have link : Rule.Ledger.LiveLink actLib := ⟨_,_,rfl,rfl,rfl⟩
    obtain ⟨name,listed,rfl⟩ := scope.crew.listed _ (Rule.Ledger.in_play link scope raw inPlay)
    have valid := (live_report sites raw inPlay).1
    have atSite := direct_site (e:=v "附身者") (by decide) (by rw [v,eval.eq_2];rfl)
      (Agree.one_run one whereAt) sites valid ok
    obtain ⟨_,read,mem⟩ := member_trace
      (Rule.Ledger.card_value (e:=v "可附") (by decide) (by rw [v,eval.eq_2];rfl) listed) attached
    rw [f,eval.eq_3,readAt] at read
    obtain ⟨_,_,_,rfl,here⟩ := mem.mpr rfl
    refine Or.inr (Or.inr ⟨?_,name,sites.attached name listed ?_,atSite⟩)
    · simpa [E.eq,eval.eq_5,v,eval.eq_2,List.lookup_cons,need,card,E.key,eval.eq_1,
        Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply] using up
    · rw [Invariant.items,need_hit read]
      exact here
  · exact False.elim (Rule.Ledger.Power.void none found)

theorem VisibleSites.before {p panel s t}
    (sites : VisibleSites p panel t.now) (atSource : BeforeCommit s t) :
    VisibleSites p panel (view 0 s).now :=
  sites.same
    ((window (t:=seqT locT) (by decide +kernel)).trans atSource.location.symm)
    ((window (t:=seqT cardT) (by decide +kernel)).trans atSource.life.symm)
    ((window (t:=seqT placeT) (by decide +kernel)).trans atSource.attached.symm)
    ((window (t:=.opt areaT) (by decide +kernel)).trans atSource.territory.symm)

/-- 制作投影只需覆盖真实选中规则和实际可发动该技能的角色。
    此约束不含盘差、次数、区域、选择路径或任一优化器的结论。 -/
structure AssignmentAt (p : Choice) (s : Snapshot) : Prop where
  selected : V.key "规则" "FS.R6" ∈ (s.now.lookup "y").toList ++ Invariant.items s.now "x" →
    p.rumour = true
  actor : ∀ a ∈ characterNames, ∀ env u w z,
    eval actLib s (personEnv (.key "卡" a) (.key "区域" z) u w env)
      (Round.skill (v "操作者") "主谋") = .ok (.b true) → a ∈ p.holders

theorem issued_auth {s k p g} (issued : Issued s g.area k)
    (scope : Rule.Ledger.Scope s.now) (sites : VisibleSites p g.prior s.now)
    (ok : g.area ∈ boardNames) (roles : AssignmentAt p s) : Authorized p g k := by
  cases k with
  | rumour => exact roles.selected issued
  | master a =>
    have inRange := Origin.reach issued scope sites ok
    obtain ⟨env,w,u,_,_,liveRun,inLive,_,_,skill⟩ := issued
    have link : Rule.Ledger.LiveLink actLib := ⟨_,_,rfl,rfl,rfl⟩
    obtain ⟨_,listed,eq⟩ := scope.crew.listed _ (Rule.Ledger.in_play link scope liveRun inLive)
    cases eq
    exact ⟨roles.actor _ listed env u w g.area skill,inRange⟩

theorem pending_authorized {c first t plus p g}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first t) (pc : t.pc = pcAt "任意提交")
    (fs : FSSelection t.now)
    (day : t.now.lookup "day" = some (.n g.prior.day))
    (phase : t.now.lookup "phase" = some (.key "文本" "5"))
    (ok : g.area ∈ boardNames) (added : t.now.lookup "adds" = some plus) (credit : Adds g.area plus)
    (sites : VisibleSites p g.prior t.now)
    (roles : ∀ s, Reach Round.program first s → s.pc = pcAt "五任意" → AssignmentAt p (view 0 s)) :
    ∃ k, t.now.lookup "pendingAct" = some (Source.stamp k g.prior.day) ∧ Authorized p g k := by
  obtain ⟨s,_,k,prev,_,before,same,mark,issued⟩ :=
    pending_issued verified init reach pc fs day phase ok added credit
  have scope := Rule.Ledger.active_scope init prev (Position.reachable_position init prev)
  have actual : Rule.Ledger.Scope (view 0 s).now :=
    scope.same (window (t:=seqT castT) (by decide +kernel))
      (window (t:=seqT locT) (by decide +kernel)) (window (t:=seqT cardT) (by decide +kernel))
  exact ⟨k,mark,issued_auth issued actual (sites.before same) ok (roles s prev before)⟩

end Joint.Plot
