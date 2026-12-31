import Protagonist.ModulePlacedKeyTransfer

/-! 异界人 ①、② 与死时重入。已核的死亡公告在自身写点登记，
    不能因同样进入 204 而再次登记一条普通揭示。 -/
namespace Joint.ModuleSupport.Delta.Announcement
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin Rule.Friendly Notice
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

def alienKeys := ["异界复活","异界提交","异界死时","异界死时提交","异界死时尾","异界死时再"]
def alienEntry (n : Node) (k : String) :=
  (!alienKeys.contains k ||
    (stableField n "activeUse" && (alienKeys.contains n.key ||
      sameE n.guard (explicit "异界人") ||
      sameE n.guard (both (no (explicit "异界人")) (explicit "异界人" 2))))) &&
    (k != "友好后段" || n.point == 203 || (alienKeys.contains n.key &&
      stableField n "activeUse" && (sourcesKey.contains n.point ||
       (stableField n "keyDays" && !Tagged.allowed n.point "揭示"))))

theorem entrances : program.nodes.all fun n => n.effect.exits.all fun q =>
    match target q.2 with | .jump k => alienEntry n k | _ => true := by decide +kernel

theorem at_jump {frame g out k} (edge : Transit s t l n frame g out)
    (pc : t.pc = pcAt k) : alienEntry n.node k = true := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp entrances _ edge.mem) (g,out) edge.entry
  rw [edge.jump pc] at ok
  exact ok

def Strange (s : State) :=
  ∃ i, ∀ r, eval program.library (Rule.Source.view (snapshot s)) r (explicit "异界人" i) = .ok (.b true)

theorem transfer {i} (stable : stableField n.node "activeUse")
    (ran : execute program s n l = .ok t)
    (old : eval program.library (Rule.Source.view (snapshot s)) env (explicit "异界人" i) = .ok (.b true)) :
    Strange t := by
  have same : (Rule.Source.view (snapshot t)).now.lookup "activeUse" =
      (Rule.Source.view (snapshot s)).now.lookup "activeUse" := by
    rw [Rule.Source.view,Rule.Source.view,restrict,restrict,
      visible_lookup (show grant program.schema 310 .now "activeUse" = some (.opt useT) from rfl),
      visible_lookup (show grant program.schema 310 .now "activeUse" = some (.opt useT) from rfl)]
    exact kept_field ran stable
  refine ⟨i,fun r => ?_⟩
  simp only [explicit,hasKey,Friendly.active,emptyUse,byKey,E.eq,E.first,Casting.get,E.pair,
    E.key,Casting.card,Deal.area,txt,Round.args0,E.n,E.empty,f,eval.eq_5,eval.eq_4,eval.eq_3,eval.eq_1,
    readAt,same] at old ⊢
  exact old

theorem arrived (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) {k} (pc : s.pc = pcAt k) (where_ : k ∈ alienKeys) :
    Strange s := by
  induction prev generalizing k with
  | initial =>
    cases same_pc ((Finale.initial_control init).2.symm.trans pc)
    contradiction
  | extend prev step ih =>
    obtain ⟨_,_,_,_,edge⟩ := transit Invariant.installed_verify init prev step
    have ok := (Bool.and_eq_true_iff.mp (at_jump edge pc)).1
    simp only [List.contains_iff_mem.mpr where_,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      Bool.or_eq_true,List.contains_iff_mem] at ok
    have active := edge.active
    rw [Rule.Progress.view,Rule.Source.actual_view edge.mem] at active
    rcases ok.2 with (member|guard)|guard
    · obtain ⟨i,declared⟩ := ih edge.pc member
      exact transfer ok.1 edge.run (declared [])
    · rw [sameE_eq guard] at active
      exact transfer ok.1 edge.run active
    · rw [sameE_eq guard] at active
      exact transfer ok.1 edge.run (checked_both active).2

theorem no_report (h : Strange s) (full : Complete program.schema (snapshot s)) :
    ¬Trigger program.library (Rule.Source.view (snapshot s)) env := by
  obtain ⟨i,active⟩ := h
  exact fun hit => not_special full (by decide) hit.1 (active env)

end Joint.ModuleSupport.Delta.Announcement
