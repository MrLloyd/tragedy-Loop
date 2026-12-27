import Rules.FriendlyGiftGraph
namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
set_option maxRecDepth 8000
set_option maxHeartbeats 950000

theorem by_key {n k row} (mem : n ∈ program.nodes) (key : n.key = k)
    (only : named k = [row]) : n = row := by
  have listed : n ∈ named k := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr key⟩
  rwa [only,List.mem_singleton] at listed

theorem live_safe {c first s}
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s) :
    ∀ k, s.pc = pcAt k → k ∈ activeRegion → Valid s Safe := by
  induction reachable with
  | initial =>
    intro k pc mem
    rw [initial_pc init] at pc
    have eq : "首队长" = k := by cases pc; rfl
    subst k
    exact False.elim ((by decide : "首队长" ∉ activeRegion) mem)
  | extend prior edge ih =>
    intro k pc dest
    obtain ⟨n,env,g,source,mem,run,bound,taken,route⟩ := into_region init prior edge pc dest
    rcases route with ⟨five,rfl⟩|six|sister|⟨inside,fixed⟩
    · exact five_entry run bound (by_key mem five rfl) taken
    · have node : n.node = slot 0 := by_key mem six rfl
      apply active_written (q := regular leader) (label := Flow.x) (cond := isDeclaration)
        (other := absentUse) run bound (by rw [node];rfl) _ (.inl rfl)
      rw [node]
      exact List.mem_iff_getElem?.mpr ⟨3,rfl⟩
    · have node : n.node = slot 10 := by_key mem sister rfl
      exact fun a h => safe_declaration (inner_entry run bound node a h)
    · exact response_or_keep run bound mem fixed (ih _ source inside)

theorem matched {v} (h : Unary.apply .fst v = .ok sister) : ∃ y, v = sister.pair y := by
  cases v <;> try contradiction
  case pair a b =>
    have same : a = sister := Except.ok.inj h
    subst a
    exact ⟨_,rfl⟩

theorem at_inner {c first s}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s) (pc : s.pc = pcAt "妹妹内调") :
    ∃ data, s.now.lookup "activeUse" = some (.just (.pair sister data)) := by
  obtain ⟨t,_,_,entry⟩ := previous verified init reachable pc (by decide) into10 rfl
  have hit := guarded entry (g := both (explicit "妹妹") (no (empty visibleMenu))) rfl
  have ok := (and_yes hit).1
  rw [explicit,hasKey,E.eq,eval.eq_5] at ok
  obtain ⟨a,read,ok⟩ := ok_bind ok
  have literal : eval program.library (atPoint t (slot 9).point) [] (byKey (card "妹妹") 1) =
      .ok sister := by
    rw [byKey,E.pair,eval.eq_5,card,E.key,E.n,eval.eq_1,eval.eq_1]
    rfl
  rw [literal] at ok
  have eq : a = sister := by simp [Bind.bind,Except.bind,Binary.apply] at ok; exact ok
  subst a
  rw [E.first,eval.eq_4] at read
  obtain ⟨value,active,firstEq⟩ := ok_bind read
  obtain ⟨y,shape⟩ := matched firstEq
  subst value
  ·
    have held := active_one active (data := y) rfl
    obtain ⟨n,l,node,run,_⟩ := entry.wrote
    refine ⟨y,?_⟩
    have keep : "activeUse" ∉ (n.node.effect.pre ++ n.node.effect.patch).map Prod.fst := by
      rw [node]; decide +kernel
    have vis : grant program.schema (slot 9).point .now "activeUse" = some (.opt useT) := by decide +kernel
    exact (untouched run keep).trans ((visible_lookup vis t.now).symm.trans held)

theorem first_inner {c first s u l}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s) (pc : s.pc = pcAt "妹妹内调")
    (edge : step program s l = .ok u) : Valid u NotSister := by
  have safe := live_safe init reachable _ pc (by decide)
  have current := at_inner verified init reachable pc
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
  obtain ⟨f,here,mem,key,_⟩ := normalized_offer norm
  rw [pc] at here
  simp only [pcAt,Control.Cursor.live.injEq,Control.Work.run.injEq] at here
  have node : n.node = slot 10 :=
    by_key mem (show n.node.key = "妹妹内调" by rw [key,← here.1]) rfl
  obtain ⟨_,_,bound,_⟩ := executed_event run
  have vis : grant program.schema 205 .now "activeUse" = some (.opt useT) := by decide +kernel
  exact fun a h => no_self safe (visible_lookup vis s.now) current (inner_entry run bound node a h)

theorem later {c first s t}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reachable : Reach program first s) (path : Rule.Progress.Leg s t)
    (safe : ∀ k, s.pc = pcAt k → k ∈ activeRegion → Valid s NotSister) :
    ∀ k, t.pc = pcAt k → k ∈ activeRegion → Valid t NotSister := by
  induction path with
  | halt => exact safe
  | @step a b z l off e path ih =>
    have edge := (reviewStep_iff.mp e).1
    apply ih (.extend reachable edge)
    intro k pc dest
    obtain ⟨n,env,g,source,mem,run,bound,_,route⟩ := into_region init reachable edge pc dest
    rcases route with ⟨five,_⟩|six|sister|⟨inside,fixed⟩
    · rw [five] at source
      exact False.elim (off "五任意" (by decide) source)
    · rw [six] at source
      exact False.elim (off "六友好" (by decide) source)
    · rw [sister] at source
      obtain ⟨data,held⟩ := at_inner verified init reachable source
      exact False.elim (safe _ source (by decide) _ held data rfl)
    · exact response_or_keep run bound mem fixed (safe _ source inside)

end Rule.Friendly.Evidence.Gift
namespace Rule.Friendly.Evidence
open Space Safety Cost Machine Round

theorem sibling_ne {c first s m t l}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (pc : s.pc = pcAt "妹妹内调")
    (edge : reviewStep program s policy l = .ok m)
    (next : Rule.Progress.Leg m t) (again : t.pc = pcAt "妹妹内调") : False := by
  have raw := (reviewStep_iff.mp edge).1
  have reachable := Reach.extend reach raw
  have start := Gift.first_inner verified init reach pc raw
  have later := Gift.later verified init reachable next (fun _ _ _ => start)
  obtain ⟨data,held⟩ := Gift.at_inner verified init (next.reachable reachable) again
  exact later _ again (by decide) _ held data rfl

end Rule.Friendly.Evidence
