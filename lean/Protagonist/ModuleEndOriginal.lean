import Protagonist.ModuleEndWitch

/-! 魔女四主线共用同一初区和 f₀ 判定。真值逐个制作行计算，量词范围
    为原制作名单，含未登场和已移除的卡，不限生者。 -/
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


namespace InitialZone
variable {z : String} {snap : Snapshot} {lib : Library} {α : Type}

def firstName : V → String
  | .pair (.key _ a) _ => a
  | _ => ""

theorem every_name {pack : String → V} {src : E} {ty : Ty} {ns : List String}
    {test : E} {env : Row}
    (recover : ∀ a, firstName (pack a) = a)
    (read : eval lib snap env src = .ok (.many .seq ty (ns.map pack)))
    (f : String → Bool)
    (one : ∀ a ∈ ns, iter lib snap env "条件卡" test (.b false) (pack a) = .ok (.b (f a))) :
    eval lib snap env (anyOf "条件卡" src test) = .ok (.b (ns.any f)) := by
  have eq : (ns.map pack).any (f ∘ firstName) = ns.any f := by
    rw [List.any_map]
    have comp : (f ∘ firstName) ∘ pack = f := funext fun x => by simp [recover]
    rw [comp]
  rw [← eq]
  apply any_of (by decide) read
  intro x m
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp m
  rw [Function.comp_apply,recover]
  exact one _ mem

def actual (r : Seed) (g : Input) (d : Digits) (t : State) (p : Panel) (a : String) : Bool :=
  witch (exactScope r g d) a (slot g d a) && 2 ≤ p.areaPlot g.p.y (found g t a)

theorem one_witch (h : AtEnd root vis.seat e t env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (notll : g.p.y ≠ "LL.R2") (mem : a ∈ d.ns) (ctx : Row) :
    iter judgements (view 80 t) ctx "条件卡" checkWitch (.b false) (initialRow r g d a) =
      .ok (.b (actual r g d t e.start.post a)) := by
  obtain ⟨s,u,pre,b,tail,xs,course⟩ := during init.1 (intact_origin dec init) h.seat h.reach h.pc (by decide)
  obtain ⟨z,inside,known⟩ := chosen dec init course.prev course.beginAt mem
  have same : found g t a = z := by rw [found,hand_unchanged course init];exact assigned known
  have hidden : a ≠ "临时工？" := fun eq => (cast dec init).hidden (eq ▸ (CastWire.reordered dec).subset mem)
  have hand : (view 80 t).now.lookup "henchman" = s.now.lookup "henchman" :=
    (window (by rfl)).trans (hand_unchanged course init)
  let p := exactScope r g d
  let rest := ("累计." ++ "条件卡",V.b false)::ctx
  have read := origin (lib:=judgements) (fields dec init h.reach) (CastWire.distinct_names (cast dec init).legal)
    mem hidden hand known (Real.pair (p.initial a (slot g d a))) rest
  rw [actual,same]
  exact and_eval (initial_face p (slot g d a) a rest) (enough_initial h dec init notll inside read)

theorem witch_hit (h : AtEnd root vis.seat e t env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (key : k ∈ witchKeys)
    (notll : g.p.y ≠ "LL.R2") :
    RuleHit t k ↔ ∃ a ∈ g.names, witch (exactScope r g d) a (slot g d a) = true ∧
      2 ≤ e.start.post.areaPlot g.p.y (found g t a) := by
  have entry : testsFor k = [anyOf "条件卡" roles checkWitch] := by
    simp only [witchKeys,List.mem_cons,List.not_mem_nil,or_false] at key
    rcases key with rfl|rfl|rfl|rfl <;> rw [literals] <;> rfl
  have test := every_name (fun _ => rfl) (f0_witches dec init h.reach (keyed k))
    (actual r g d t e.start.post) (fun a mem => one_witch h dec init notll mem _)
  rw [hit_bool entry test]
  simp only [List.any_eq_true,actual,Bool.and_eq_true,decide_eq_true_eq,(CastWire.reordered dec).mem_iff]

end InitialZone

end Joint.ModuleSupport.Delta
