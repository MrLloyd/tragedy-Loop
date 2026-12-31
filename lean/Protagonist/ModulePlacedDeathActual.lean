import Protagonist.ModulePlacedDeathRows

/-! 所有 deathOrigins 写点逐步归纳。冻结时的同槽来自实际原史；即使后来死亡、
    升槽、移动或揭示标签在盘差另一侧，三种允许的面均不受这些更新影响。 -/
namespace Joint.ModuleSupport.Delta.KeyDeath
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

variable {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}

def saved (n : Node) := stableField n "deathOrigins" ||
  Agree.containsWrite n.effect.patch "deathOrigins" (.empty .seq Death.originT) ||
  (Agree.containsWrite n.effect.pre "deathOrigins" (.empty .seq Death.originT) &&
    !(n.effect.patch.map Prod.fst).contains "deathOrigins") ||
  (Rule.Source.prior n "deathOrigins" && Agree.containsWrite n.effect.patch "deathOrigins"
    (.cond Friendly.wantsRise (f "deathOrigins") (.empty .seq Death.originT))) ||
  (!beforeReset.contains n.key && Real.roleKeys.all (Rule.Source.prior n) &&
   Agree.containsWrite n.effect.patch "deathOrigins" (expr "G3.死亡来源") &&
   Agree.containsWrite n.effect.patch "dead" (expr "G3.死亡集"))

theorem saves : program.nodes.all saved = true := by decide +kernel

theorem at_source (h : FromStep s n l ms env mid raw old post wire)
    (prior : Real.roleKeys.all (Rule.Source.prior n.node) = true) :
    ∀ k ∈ Real.roleKeys, (Rule.Source.view mid).now.lookup k = s.now.lookup k := by
  have access : Real.roleKeys.all (fun k => (grant program.schema 310 .now k).isSome) := by
    decide +kernel
  intro k mem
  obtain ⟨_,look⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp access _ mem)
  exact (visible_lookup look _).trans (h.frame (List.all_eq_true.mp prior _ mem))

def Knows (z : Seed) (g : Input) (d : Digits) (r : Row) : Prop :=
  ∀ p, orig p ∈ Invariant.items r "deathOrigins" → named p →
    Real.host p.1 ∈ g.names ∧ frozenTag p.2.1 ∧ z.m ≠ "AHR" ∧
    ∀ x, (exactScope z g d).current x p.1 (Real.slot g d p.1) = p.2.1

theorem origin_commit (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (loaded : ∃ p, Make.loadSlots z.m p = .ok g.p)
    (prev : Reach program root s) (act : ActualStep s t n l ms)
    (h : FromStep s n l ms env mid raw old post wire)
    (later : n.node.key ∉ beforeReset)
    (prior : Real.roleKeys.all (Rule.Source.prior n.node) = true)
    (origins : ("deathOrigins",expr "G3.死亡来源") ∈ n.node.effect.patch)
    (dead : ("dead",expr "G3.死亡集") ∈ n.node.effect.patch) :
    Knows z g d t.now := by
  obtain ⟨_,_,_,edge⟩ := act.transit init.1 prev
  have tbl := Real.table_at dec init prev edge.pc later (seat := "0") (by decide) (at_source h prior)
  obtain ⟨rows,made,read⟩ := patch_at h act.ran origins
  obtain ⟨_,killed,after⟩ := patch_at h act.ran dead
  have source : Linked program.library "G3.死亡来源" "_单位" Death.origins := ⟨_,_,rfl,rfl,rfl⟩
  have death : Linked program.library "G3.死亡集" "_单位" Death.deadAfter := ⟨_,_,rfl,rfl,rfl⟩
  rw [unit_call source] at made
  rw [unit_call death] at killed
  intro p mem flag
  rw [Invariant.items,read] at mem
  have has : Has (orig p) rows := by
    obtain ⟨_,_,_,_,eq,_⟩ := Event.Routes.each_collected made
    rw [eq] at mem ⊢
    exact ⟨_,_,_,rfl,mem⟩
  obtain ⟨⟨_,new,inside⟩,⟨_,role,arg⟩,tag⟩ := collected made has flag
  have on : .key "卡" p.1 ∈ Invariant.items t.now "dead" := by
    obtain ⟨_,_,_,eq,seen⟩ := dead_of killed new inside
    rw [Invariant.items,after,eq]
    exact seen
  have reach := Reach.extend prev act.edge
  have pos := Position.reachable_position init.1 reach
  have list := (original_host dec init reach p.1).mp (pos.inScope _ (pos.gone _ on)).1
  have raw := raw_dealt tbl list (Real.listed dec init list) tag arg role
  exact ⟨list,tag,retained (sides_actual dec init) (tbl.cast.native loaded p.1) tag raw⟩

theorem knows_at (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (loaded : ∃ p, Make.loadSlots z.m p = .ok g.p)
    (prev : Reach program root s) : Knows z g d s.now := by
  induction prev with
  | initial =>
    have empty := initial_field (k := "deathOrigins") (v := .many .seq Death.originT []) init.1
      (by decide) (by decide +kernel) rfl
    intro p mem
    simp [Invariant.items,empty] at mem
  | extend prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨env,mid,raw,old,post,wire,h⟩ := from_step init.1 prev act.norm act.lab act.sent
    have check := List.all_eq_true.mp saves _ h.node
    simp only [saved,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
      List.contains_iff_mem] at check
    rcases check with (((fixed|clear)|⟨pre,post⟩)|⟨prior,guard⟩)|⟨⟨⟨late,read⟩,made⟩,dead⟩
    · intro p mem;rw [Invariant.items,kept_field act.ran fixed] at mem;exact ih p mem
    · obtain ⟨_,run,look⟩ := patch_at h act.ran (Agree.containsWrite_mem clear)
      rw [E.empty,eval.eq_1] at run;cases run
      intro p mem
      simp [Invariant.items,look] at mem
    · obtain ⟨_,_,run,look⟩ := pre_lookup act.ran (Agree.containsWrite_mem pre) (by simpa using post)
      rw [E.empty,eval.eq_1] at run;cases run
      intro p mem
      simp [Invariant.items,look] at mem
    · obtain ⟨_,run,look⟩ := patch_at h act.ran (Agree.containsWrite_mem guard)
      rcases Event.Bound.cond_result run with same|clear
      · rw [f,eval.eq_3,readAt,Rule.Source.view,restrict,visible_lookup
          (show grant program.schema 310 .now "deathOrigins" = some (.many .seq Death.originT) from rfl),
          h.frame prior] at same
        intro p mem
        rw [Invariant.items,look,←need_hit same] at mem
        exact ih p mem
      · rw [E.empty,eval.eq_1] at clear;cases clear
        intro p mem
        simp [Invariant.items,look] at mem
    · exact origin_commit dec init loaded prev act h (by simpa using late) read
        (Agree.containsWrite_mem made) (Agree.containsWrite_mem dead)

theorem actual_notice (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (loaded : ∃ p, Make.loadSlots z.m p = .ok g.p)
    (prev : Reach program root s)
    (h : FromStep s n l ms env mid raw old post wire)
    (point : n.node.point ∈ points)
    (ran : execute program s n l = .ok t)
    {m} (mem : m ∈ old) (kind : m.kind = "揭示") :
    ∃ a k, m = ⟨who,"揭示",[a,k]⟩ ∧ Real.host a ∈ g.names ∧ frozenTag k ∧ z.m ≠ "AHR" ∧
      ∀ x, (exactScope z g d).current x a (Real.slot g d a) = k := by
  have full := (Invariant.reachable_layout init.1 prev).1
  obtain ⟨p,known,rfl,enabled⟩ := (trigger_mark h full point ran (a := "0") (by decide)).1 _ mem kind
  exact ⟨p.1,p.2.1,rfl,knows_at dec init loaded prev p known enabled⟩

end Joint.ModuleSupport.Delta.KeyDeath
