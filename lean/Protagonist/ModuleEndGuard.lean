import Protagonist.ModuleEndOriginal

/-! 公告存在时，初区全已知才可要求有魔女见证；没有公告时，未知
    只会丢失部分真见证，任何已定位的真命中仍能反向推出正式失败。 -/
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

def targets (c : Context) (p : Scope) (b : Panel) :=
  (p.names.filter fun a => (c.initialArea b.cycle a).any fun z => 2 ≤ b.areaPlot p.plan.y z).map
    fun a => p.slot a (witch p a)

theorem target_iff (h : AtEnd root vis.seat e t env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (rest : Reach Round.program t x) (other : q.header.m ≠ "FS")
    (key : k ∈ witchKeys) (notll : g.p.y ≠ "LL.R2") :
    let c := observed x q vis
    let hit := Selected (targets c (exactScope r g d) e.start.post)
    (hit → RuleHit t k) ∧
      ((∀ a ∈ g.names, (c.initialArea e.start.post.cycle a).isSome) → RuleHit t k → hit) := by
  obtain ⟨s,u,pre,b,tail,xs,course⟩ := during init.1 (intact_origin dec init) h.seat h.reach h.pc (by decide)
  let c := observed x q vis
  let p := exactScope r g d
  have pos {a z} (mem : a ∈ g.names) (loc : c.initialArea e.start.post.cycle a = some z) :
      found g t a = z := by
    rw [h.cycle dec init] at loc
    exact locate_initial course dec init h.seat rest other ((CastWire.reordered dec).symm.subset mem) loc
  have read {a} (mem : a ∈ g.names) : p.read a "0" = some (slot g d a) := by
    have hidden : a ≠ "临时工？" := fun eq => (cast dec init).hidden (eq ▸ mem)
    exact (cast dec init).read (by simpa [Real.host,hidden] using mem)
  dsimp only
  rw [witch_hit h dec init key notll]
  constructor
  · rintro ⟨test,m,yes⟩
    obtain ⟨a,valid,rfl⟩ := List.mem_map.mp m
    obtain ⟨inside,hit⟩ := List.mem_filter.mp valid
    refine ⟨a,inside,?_,?_⟩
    · change ((p.slot a (witch p a)).holds "0") = true at yes
      simpa only [Scope.slot,read inside,Option.any_some] using yes
    · cases zone : (observed x q vis).initialArea e.start.post.cycle a with
      | none => rw [zone] at hit;contradiction
      | some z =>
        rw [pos inside zone]
        rw [zone,Option.any_some] at hit
        exact of_decide_eq_true hit
  · rintro known ⟨a,inside,yes,hit⟩
    obtain ⟨z,zone⟩ := Option.isSome_iff_exists.mp (known a inside)
    have valid : ((observed x q vis).initialArea e.start.post.cycle a).any
        (fun z => 2 ≤ e.start.post.areaPlot g.p.y z) = true := by
      rw [zone,Option.any_some,← pos inside zone]
      exact decide_eq_true hit
    have chosen : a ∈ p.names.filter (fun a =>
        (c.initialArea e.start.post.cycle a).any fun z => 2 ≤ e.start.post.areaPlot p.plan.y z) :=
      List.mem_filter.mpr ⟨inside,valid⟩
    refine ⟨_,List.mem_map_of_mem (f:=fun a => p.slot a (witch p a)) chosen,?_⟩
    simpa only [Scope.slot,read inside,Option.any_some] using yes

def unknown (c : Context) (g : Input) (b : Panel) (k : String) :=
  witchKeys.contains k && g.names.any fun a => (c.initialArea b.cycle a).isNone

theorem witch_check (h : AtEnd root vis.seat e t env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (rest : Reach Round.program t x) (other : q.header.m ≠ "FS")
    (key : k ∈ witchKeys) (used : actualY (observed x q vis) (exactScope r g d) e.start.post = some k)
    (valid : (e.has "失败" && unknown (observed x q vis) g e.start.post k) ≠ true)
    (reported : e.has "失败" = true ↔ sideLoss g e.start.post = true ∨ RuleHit t k ∨
      Selected (anyGone (exactScope r g d) e.start.post)) :
    e.has "失败" = true ↔ publicLoss (observed x q vis) (exactScope r g d) e k = true ∨
      Selected (individualLoss (observed x q vis) (exactScope r g d) e.start.post k) := by
  let c := observed x q vis
  let p := exactScope r g d
  obtain ⟨back,forward⟩ := target_iff h dec init rest other key (witch_main dec init key used)
  have known (yes : e.has "失败" = true) : ∀ a ∈ g.names, (c.initialArea e.start.post.cycle a).isSome := by
    intro a mem
    cases read : c.initialArea e.start.post.cycle a with
    | some z => rfl
    | none =>
      apply False.elim
      apply valid
      exact Bool.and_eq_true_iff.mpr ⟨yes,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr key,
        List.any_eq_true.mpr ⟨a,mem,by change (c.initialArea _ _).isNone = _;rw [read];rfl⟩⟩⟩
  have eq : publicLoss c p e k = (sideLoss g e.start.post || false) ∧
      individualLoss c p e.start.post k = anyGone p e.start.post ++ targets c p e.start.post := by
    simp only [witchKeys,List.mem_cons,List.not_mem_nil,or_false] at key
    rcases key with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  change _ ↔ publicLoss c p e k = true ∨ Selected (individualLoss c p e.start.post k)
  rw [eq.1,eq.2,Bool.or_false,chosen_append]
  constructor
  · intro yes
    rcases reported.mp yes with direct|hit|gone
    · exact .inl direct
    · exact .inr (.inr (forward (known yes) hit))
    · exact .inr (.inl gone)
  · rintro (direct|gone|selected)
    · exact reported.mpr (.inl direct)
    · exact reported.mpr (.inr (.inr gone))
    · exact reported.mpr (.inr (.inl (back selected)))

end InitialZone

end Joint.ModuleSupport.Delta
