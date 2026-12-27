import Rules.EventKeyOptional

/-! F8 的待处理伤亡来源。排除在请求仍旧存活时切换来源的任意可达路径。 -/
namespace Rule.Source
open Casting Space.Cost Space.Safety Machine Event.Evidence Invariant
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

theorem coherent_step {c first s u l}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (prev : Reach Round.program first s) (edge : step Round.program s l = .ok u)
    (ih : Coherent s) : Coherent u := by
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
  obtain ⟨_,_,mem,_⟩ := normalized_offer norm
  obtain ⟨env,g,out,bound,hit,guard,land⟩ := Agree.taken_exit run
  have full := (Invariant.reachable_layout init prev).1
  have pc := pc_key init prev norm
  obtain ⟨ok,landing⟩ := incoming (s:=s) (u:=u) (n:=n) mem hit land
  have old := ih.2 _ pc
  have stay (on : active (target out) = true) (holds : Associated u) : Coherent u :=
    ⟨holds,fun k here off => False.elim (off (landing on k here))⟩
  simp only [validDeath,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  rcases ok with (((⟨fixed,idle|⟨⟨on,serial⟩,batch⟩⟩|reset)|clear)|⟨alive,writer⟩)|choice
  · apply empty_coherent
    rw [NoClaims,items,same_field run fixed]
    exact old (by intro h; rw [List.contains_iff_mem.mpr h] at idle; contradiction)
  · apply stay on
    simpa only [Associated,items,nat,same_field run fixed,same_field run serial,
      same_field run batch] using ih.1
  · exact empty_coherent (by rw [NoClaims,items,cleared run reset];rfl)
  · obtain ⟨_,_,_,_,e,look⟩ := committed full mem run bound clear
    rw [Death.empty,E.empty,eval.eq_1] at e
    cases e
    exact empty_coherent (by rw [NoClaims,items,look])
  · apply stay alive
    simp only [sourceRow,Bool.or_eq_true,Bool.and_eq_true] at writer
    rcases writer with (⟨w,h⟩|⟨w,h⟩)|event
    · exact from_single full mem run bound w h
    · exact from_dusk full mem run bound w h
    · obtain ⟨i,hi,key⟩ := List.any_eq_true.mp event
      rw [List.mem_range] at hi
      rw [beq_iff_eq] at key
      have h := reachable_bound init prev _ pc
      rw [key,(visits i hi).1] at h
      exact from_event full mem run bound key hi h
  · rw [actual_view mem] at guard
    rcases special_write full mem run bound old guard choice with none|⟨on,good⟩
    · exact empty_coherent none
    · exact stay on good

theorem reachable_claims {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) : Coherent s := by
  induction reachable with
  | initial =>
    have seed : first.now.lookup "deathRequests" = some release :=
      initial_field init (by decide) (by decide +kernel) rfl
    exact empty_coherent (by rw [NoClaims,items,seed];rfl)
  | extend prev edge ih => exact coherent_step init prev edge ih

theorem reachable_requests {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) :
    ∀ e ∈ items s.now "deathRequests", key e ∈ items s.now "sources" ∨ key e = V.n (nat s.now "serial") := by
  have access : grant Round.program.schema 310 .now "deathRequests" = some Death.bagTy :=
    by decide +kernel
  obtain ⟨v,read,t⟩ := complete_reads (Invariant.reachable_layout init reachable).1 310 .now _ _ access
  obtain ⟨xs,rfl,elements⟩ := typed_many t
  rw [readAt,restrict,visible_lookup access] at read
  have actual : s.now.lookup "deathRequests" = some (.many .bag Death.requestTy xs) := need_hit read
  intro e member
  rw [items,actual] at member
  obtain ⟨a,b,rfl,_,_⟩ := typed_pair (elements _ member)
  exact (reachable_claims init reachable).1 a b (by rw [items,actual];exact member)

end Rule.Source
