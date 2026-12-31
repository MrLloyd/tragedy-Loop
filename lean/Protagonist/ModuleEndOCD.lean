import Protagonist.ModuleEndCondition

/-! AHR.R3 的原始轮末求值与同一分配的检查双向等价。只取本人槽，
    当前面变化不能令反面是关键人物的强迫症成为该条来源。 -/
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

def test := E.bind "槽表" slots (anyOf "条件卡" roster clause)

def candidates (b : Panel) (p : Scope) :=
  ((residentsAt b).filter fun a =>
    a != "临时工？" && Make.ordinary a && weight b a).map fun a => p.slot a roleTest

theorem official (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p) :
    RuleHit u "AHR.R3" ↔ ∃ a ∈ g.names, total g d e.start.post a = true := by
  have run : eval judgements (view 80 u) (keyed "AHR.R3") test =
      .ok (.b (d.ns.any (total g d e.start.post))) := by
    rw [test,eval.eq_7,stock_at dec init h.reach loaded]
    have roster := (InitialZone.fields dec init h.reach).roster
    exact InitialZone.every_name (fun _ => rfl) (field_now roster)
      (total g d e.start.post) (fun a m => one h dec init loaded _ m)
  rw [hit_bool (by rw [literals];rfl) run]
  simp only [List.any_eq_true,(CastWire.reordered dec).mem_iff]

theorem complete (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p) {c : Context} :
    Matches u c r g d e "AHR.R3" := by
  let b := e.start.post
  let p := exactScope r g d
  have listed := (h.board dec init).sites.listed dec init h.reach
  refine match_roles (tests:=candidates b p) ?_ rfl rfl
  rw [official h dec init loaded]
  constructor
  · rintro ⟨a,mem,ok⟩
    have real : a ≠ "临时工？" := fun eq => (cast dec init).hidden (eq ▸ mem)
    have present : Real.host a ∈ g.names := by simpa [Real.host,real] using mem
    simp only [total,Bool.and_eq_true,List.contains_iff_mem] at ok
    obtain ⟨⟨⟨⟨valid,role⟩,source⟩,resident⟩,enough⟩ := ok
    have hit : a ∈ (residentsAt b).filter (fun a =>
        a != "临时工？" && Make.ordinary a && weight b a) :=
      List.mem_filter.mpr ⟨resident,by simp [real,valid,enough,b]⟩
    refine ⟨_,List.mem_map_of_mem (f:=fun a => p.slot a roleTest) hit,?_⟩
    simp only [p,Scope.slot,(cast dec init).read present,Option.any_some,roleTest,role,source,Bool.true_and]
  · rintro ⟨z,m,holds⟩
    obtain ⟨a,inside,rfl⟩ := List.mem_map.mp m
    obtain ⟨mem,ok⟩ := List.mem_filter.mp inside
    simp only [Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨⟨real,valid⟩,enough⟩ := ok
    have present : Real.host a ∈ g.names := by
      rcases List.mem_append.mp mem with yes|yes
      · exact listed.active yes
      · exact listed.2 a (List.mem_filter.mp yes).1
    simp only [p,Scope.slot,(cast dec init).read present,Option.any_some,roleTest,Bool.and_eq_true] at holds
    refine ⟨a,by simpa [Real.host,real] using present,?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨valid,holds.1⟩,holds.2⟩,List.contains_iff_mem.mpr mem⟩,enough⟩

end ConditionCard

end Joint.ModuleSupport.Delta
