import Protagonist.ModuleEndInferred

/-! AHR.R3 读取原“分配卡”而非复制后的表里。省写时只有同面唯一
    来源可以补齐，显写时袋的成员关系不依赖排列或重复。 -/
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


namespace ConditionCard
open Rule.Space
variable {x y w : Slot} {stock : List Slot} {code : Nat}

variable {snap : Snapshot} {lib : Library}

def point : V := .pair (.key "规则" "AHR.R3") (.n 1)
def recorded := (Casting.source row).has ((rule "AHR.R3").pair (.n 1))
def included (x : Slot) := x.sources.contains ("AHR.R3",1)

theorem member {xs : List (String × Nat)} :
    point ∈ xs.map CastWire.source ↔ ("AHR.R3",1) ∈ xs := by
  constructor
  · intro m
    obtain ⟨⟨k,n⟩,hit,eq⟩ := List.mem_map.mp m
    cases eq;exact hit
  · intro h
    exact List.mem_map_of_mem h

theorem record_eval {vs : List V}
    (read : eval lib snap env (Casting.source row) = .ok (.many .bag sourceT vs))
    (same : point ∈ vs ↔ ("AHR.R3",1) ∈ x.sources) :
    eval lib snap env recorded = .ok (.b (included x)) := by
  have expr : eval lib snap env ((rule "AHR.R3").pair (.n 1)) = .ok point := by
    rw [E.pair,rule,E.key,E.n,eval.eq_5,eval.eq_1,eval.eq_1];rfl
  rw [recorded,E.has,Death.eval_at_bin _ read expr]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simpa [included] using same

theorem source_eval (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (look : (d.given g).lookup a = some w) (ctx : Row)
    (mem : x ∈ g.stock) (given : Written g.stock x w) (front : x.front = "强迫症") :
    eval lib snap (context g d a ctx) recorded =
      .ok (.b (x.sources.isEmpty || included x)) := by
  have slot : x ∈ g.p.slots := (List.mem_append.mp mem).resolve_right (by
    intro common
    have blank := (List.mem_replicate.mp common).2
    rw [blank] at front;contradiction)
  obtain ⟨p,load⟩ := loaded
  have live := nonempty load slot
  rw [show x.sources.isEmpty = false from Bool.eq_false_iff.mpr (fun e => live (List.isEmpty_iff.mp e)),
    Bool.false_or]
  have actual := (displayed (lib:=lib) (snap:=snap) look ctx).2
  have blank : eval lib snap (context g d a ctx) (Casting.empty (castSources row)) =
      .ok (.b (w.sources.isEmpty)) := by
    rw [Casting.empty,E.eq,E.size,E.n,eval.eq_5,eval.eq_4,actual,eval.eq_1]
    cases ws : w.sources <;> simp [Unary.apply,Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure]
  by_cases yes : w.sources = []
  · have only : ∀ z ∈ g.stock, facesOnly z = facesOnly x → z.sources = x.sources := by
      rcases given.2 with perm|same
      · rw [yes] at perm
        exact False.elim (live (List.Perm.nil_eq perm).symm)
      · exact same.2
    refine record_eval (vs:=x.sources.map CastWire.source) ?_ member
    rw [Casting.source,Death.eval_cond blank,yes,if_pos (by rfl)]
    exact inferred look ctx slot given.1 only
  · have perm := given.2.resolve_right (fun skipped => yes skipped.1)
    let values := arrange .bag (fun x y : V => decide ((Lean.toJson x).compress ≤ (Lean.toJson y).compress))
      (w.sources.map CastWire.source)
    refine record_eval (vs:=values) ?_ ?_
    · rw [Casting.source,Death.eval_cond blank,if_neg (fun e => yes (List.isEmpty_iff.mp e)),
        mask,eval.eq_4,actual];rfl
    · simp only [values,arrange,List.mem_mergeSort,member,perm.mem_iff]

end ConditionCard

end Joint.ModuleSupport.Delta
