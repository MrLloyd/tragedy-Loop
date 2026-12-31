import Protagonist.ModuleEndDemandCommit

/-! 死时节点的前驱没有越过未提交的死亡冻结。即使经过布道者选择
    和显式提交，主死位真也意味着主死要求已经记入。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace Prior
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


theorem no_suppression (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (pc : t.pc = pcAt k) (inside : k ∈ touched)
    (none : ¬demand t.now "主人公死亡") : ¬danger (snapshot t) := by
  induction reach generalizing k with
  | initial =>
    rw [same_pc (pc.symm.trans (Finale.initial_control init).2)] at inside
    exact False.elim ((by decide : "首队长" ∉ touched) inside)
  | @extend s t l prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨_,g,out,tr⟩ := act.transit init prev
    have check := List.all_eq_true.mp (List.all_eq_true.mp all_touched _ tr.mem) (g,out) tr.entry
    rw [tr.jump pc,touchedStep,List.contains_iff_mem.mpr inside,Bool.not_true,Bool.false_or] at check
    simp only [Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at check
    rcases check with death|⟨⟨inScope,frozen⟩,asks⟩
    · exact frozen_commit init prev act death none
    rw [demand,Invariant.items,tr.unchanged asks] at none
    have old := ih tr.pc inScope none
    simpa only [danger,snapshot,tr.unchanged frozen] using old

theorem tail_clear (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s) (act : ActualStep s t n l ms)
    (h : FromStep s n l ms env mid raw old post wire) (node : onTrigger n.node = true)
    (none : ¬demand s.now "主人公死亡") : ¬danger (Rule.Source.view mid) := by
  obtain ⟨_,_,_,tr⟩ := act.transit init prev
  simp only [onTrigger,Bool.and_eq_true,List.contains_iff_mem] at node
  have prior : Rule.Source.prior n.node "frozenDeath" = true :=
    by
      have st := node.1.1.2
      rw [Rule.Source.prior,Bool.not_eq_true',Bool.eq_false_iff]
      intro hit
      have mem := List.mem_append_left (n.node.effect.patch.map Prod.fst) (List.contains_iff_mem.mp hit)
      rw [stableField,List.map_append,List.contains_iff_mem.mpr mem] at st
      contradiction
  rintro ⟨x,y,found⟩
  rw [Rule.Source.view,restrict,visible_lookup (show Rule.grant Round.program.schema 310
      .now "frozenDeath" = some Death.changesTy by rfl),h.frame prior] at found
  exact no_suppression init prev tr.pc node.1.1.1.1.1 none ⟨x,y,found⟩

def fatal (s : State) := ∃ p : KeyDeath.Person,
  KeyDeath.orig p ∈ Invariant.items s.now "deathOrigins" ∧ p.2.2.1 = true

def originFatal : V → Bool
  | .pair _ (.pair _ (.pair (.b yes) _)) => yes
  | _ => false

theorem death_test (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s)
    (h : FromStep s n l ms env mid raw old post wire) (node : onTrigger n.node = true) :
    ∃ flag, (fatal s ↔ flag = true) ∧
      ∀ lib r, eval lib (Rule.Source.view mid) r Dusk.keyDeath = .ok (.b flag) := by
  obtain ⟨_,_,installed⟩ := h.before
  obtain ⟨xs,ps⟩ := KeyDeath.people_at (install_complete (Invariant.reachable_layout init prev).1 installed)
  simp only [onTrigger,Bool.and_eq_true] at node
  have read := ps
  rw [KeyDeath.People,Rule.Source.view,restrict,visible_lookup
    (show Rule.grant Round.program.schema 310 .now "deathOrigins" =
      some (.many .seq Death.originT) from rfl),h.frame node.1.1.1.2] at read
  refine ⟨(xs.map KeyDeath.orig).any originFatal,?_,?_⟩
  · rw [fatal,Invariant.items,read,List.any_eq_true]
    constructor
    · rintro ⟨p,m,hit⟩
      exact ⟨_,m,hit⟩
    · rintro ⟨_,m,hit⟩
      obtain ⟨p,member,rfl⟩ := List.mem_map.mp m
      exact ⟨p,List.mem_map_of_mem member,hit⟩
  · intro lib r
    apply any_of (by decide) (field_now ps) originFatal
    intro x m
    obtain ⟨⟨a,k,f,g⟩,_,rfl⟩ := List.mem_map.mp m
    rw [iter,E.first,eval.eq_4,E.second,eval.eq_4,E.second,eval.eq_4,v,eval.eq_2]
    rfl

end Prior

end Joint.ModuleSupport.Delta
