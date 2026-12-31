import Protagonist.ModulePlacedKeyOnly

/-! 仅在实际请求揭示时比较读值，排除幻想②对附区的改写。 -/
namespace Joint.ModuleSupport.Delta.Announcement
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin Rule.Friendly Notice
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

theorem tags {r : Row} (full : Complete program.schema mid) :
    ∃ k, eval program.library (Rule.Source.view mid) r Friendly.active.first =
      .ok (Ledger.Friend.holder k) := by
  obtain ⟨_,run,typed⟩ := read_total (env := r) (e := Friendly.active.first) (ty := keyT)
    full closed310 rfl
  obtain ⟨_,_,rfl,x,y⟩ := typed_pair typed
  obtain ⟨a,rfl⟩ := typed_key x
  obtain ⟨i,rfl⟩ := typed_nat y
  exact ⟨(a,i),run⟩

theorem not_special {name i} (full : Complete program.schema mid)
    (known : name ∈ ["幻想","异界人"])
    (test : eval program.library (Rule.Source.view mid) env asks = .ok (.b true))
    (active : eval program.library (Rule.Source.view mid) env (explicit name i) = .ok (.b true)) :
    False := by
  obtain ⟨key,tag⟩ := tags (r:=env) full
  obtain rfl := Ledger.Friend.approval_key tag active
  rcases or_cond test with ⟨self,_⟩|⟨_,other⟩
  · have h := Ledger.Friend.names_in tag self
    simp at known
    rcases known with rfl|rfl <;> simp at h
  · have h := Ledger.Friend.names_in tag other
    simp at known
    rcases known with rfl|rfl <;> simp at h

def anchor := ["activeUse","roleMap","meter","y","roster"]

def commit (n : Node) := anchor.all (stableField n) &&
  Agree.containsWrite n.effect.patch "attached" withoutCurse

theorem originated (h : FromStep s n l ms env mid raw old post wire) (point : n.node.point = 203) :
    commit n.node = true := by
  have pos : n.node ∈ program.nodes.filter (·.point == 203) :=
    List.mem_filter.mpr ⟨h.node,beq_iff_eq.mpr point⟩
  change n.node ∈ [Rule.Progress.row "友好提交" 0,Rule.Progress.row "友好提交" 1] at pos
  rw [List.mem_cons,List.mem_singleton] at pos
  rcases pos with p|p <;> rw [p] <;> decide +kernel

theorem asks_kept (h : FromStep s n l ms env (snapshot s) raw old post wire)
    (point : n.node.point = 203) (ran : execute program s n l = .ok t) :
    EqualOn (Rule.Source.view (snapshot s)) (Rule.Source.view (snapshot t)) anchor := by
  have checked := (Bool.and_eq_true_iff.mp (originated h point)).1
  have access : anchor.all (fun k => (grant program.schema 310 .now k).isSome) := by decide +kernel
  intro k m
  obtain ⟨_,look⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp access _ m)
  simp only [Rule.Source.view,restrict,visible_lookup look,snapshot,kept_field ran
    (List.all_eq_true.mp checked k m)]

theorem fixed_core (h : FromStep s n l ms env (snapshot s) raw old post wire)
    (point : n.node.point = 203) (ran : execute program s n l = .ok t)
    (full : Complete program.schema (snapshot s))
    (asked : eval active_lib (Rule.Source.view (snapshot s)) active_env asks = .ok (.b true)) :
    EqualOn (Rule.Source.view (snapshot s)) (Rule.Source.view (snapshot t)) baseKeys := by
  have stable := asks_kept h point ran
  have within : ∀ k ∈ baseKeys, k ∈ anchor ∨ k = "attached" := by decide
  intro k mem
  rcases within k mem with inside|rfl
  · exact stable _ inside
  have test : eval program.library (Rule.Source.view (snapshot s)) env asks = .ok (.b true) := by
    rw [← paired (l:=active_env) (fun _ _ => rfl) (fun _ _ => rfl)
      (by intro _ h;contradiction) tests.2.2]
    exact asked
  obtain ⟨_,run,look⟩ := patch_at h ran
    (Agree.containsWrite_mem (Bool.and_eq_true_iff.mp (originated h point)).2)
  rcases or_cond run with ⟨no,_⟩|⟨_,access⟩
  · exact False.elim (not_special full (by decide) test no)
  rw [f,eval.eq_3,readAt] at access
  rw [need_hit access]
  exact ((visible_lookup (show grant program.schema 310 .now "attached" =
    some (.many .seq placeT) from rfl) _).trans look).symm

theorem shifted {r} (h : FromStep s n l ms env (snapshot s) raw old post wire)
    (point : n.node.point = 203) (ran : execute program s n l = .ok t)
    (full : Complete program.schema (snapshot s)) (later : Complete program.schema (snapshot t)) :
    Trigger active_lib (Rule.Source.view (snapshot s)) active_env ↔
      Trigger program.library (Rule.Source.view (snapshot t)) r := by
  have stable := asks_kept h point ran
  have kept := paired (l:=active_env) (r:=r)
    (s:=Rule.Source.view (snapshot s)) (t:=Rule.Source.view (snapshot t))
    (fun _ h => stable _ (by cases List.mem_singleton.mp h;decide))
    (fun _ h => stable _ (by cases List.mem_singleton.mp h;decide))
    (by intro _ m;contradiction) tests.2.2
  by_cases ask : eval active_lib (Rule.Source.view (snapshot s)) active_env asks = .ok (.b true)
  · exact roles_equal full later (fixed_core h point ran full ask)
  simp only [Trigger,←kept,ask,false_and]

end Joint.ModuleSupport.Delta.Announcement
