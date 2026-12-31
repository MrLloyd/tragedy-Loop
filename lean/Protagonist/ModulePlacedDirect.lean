import Protagonist.ModulePlacedImpactDates

/-! 直接写入下一日限制的全部节点。友好后段另须跨两步同步。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost
  Rule.Deal.Evidence Rule.Progress Rule.Round Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2000000

theorem direct_sources {j root a} (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (auth : a ∈ who) : oneSource root a := by
  intro s t n l ms prev act src
  obtain ⟨env,mid,raw,old,post,wire,h⟩ := from_step init prev act.norm act.lab act.sent
  have full := (Invariant.reachable_layout init prev).1
  have fixed := (time_usable h full (by rw [keyWrites,List.contains_iff_mem.mpr src];rfl)).2
  have mark : marked s t (rawKey a old) := by
    by_cases point : n.node.point = 207
    · exact (ninja_mark h full point act.ran auth).2
    by_cases end_ : n.node.point = 218
    · exact (completion_mark h full end_ act.ran auth).2
    by_cases impact : n.node.point = 311
    · exact KeyImpact.impact_mark init prev h full impact act.ran auth
    have death : n.node.point ∈ KeyDeath.points := by
      simp [sourcesKey,point,end_,impact] at src
      simpa [KeyDeath.points] using src
    exact (KeyDeath.trigger_mark h full death act.ran auth).2
  intro k bound
  rw [mark k bound,witnessed init safe auth prev act h fixed]

end Joint.ModuleSupport.Delta
