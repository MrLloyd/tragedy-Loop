import Protagonist.EntryPartition

/-! 第四层各必要条件在第五层的实际实例。每次只取一个制作和一条原史。
    交集只发生于同一激活分支，不对不同的授权列、卡面、效果来源各求一个证人。 -/
namespace Joint.Fourth
open Lean Rule Machine CastStage SlotRelation
set_option maxRecDepth 22000
set_option maxHeartbeats 1200000

variable {q : Query} {j : Json} {root s t u : State} {l : Label}
  {pre post : List Label} {o : Origin} {cap i : Nat}

structure Supports (q : Query) (s : State) (l : Label) (t : State) (n : Normal) : Prop where
  normal : normalize Round.program s = .ok (some n)
  source : l ∈ n.labels
  actual : execute Round.program s n l = .ok t
  before : fits q.target s = true
  after : fits q.target t = true
  action : Action.keep q.target s n l.values = true
  effect : EffectSupport.keep q.target s n l.values = true
  future : Interval.keep q.target s n l.values = true
  exact : ∀ k, Interval.back q.target k (Interval.projectAt q.target t) = true
  active : ∀ visited, l ∉ visited →
    l.values ∈ Action.rows q.target s n visited ∧ l ∈ Frontier.remaining false q.target s n visited

theorem from_step (init : Start q j root) (left : replay Round.program root pre = .ok s)
    (actual : step Round.program s l = .ok t) (right : replay Round.program t post = .ok u)
    (hit : exactView q.target u = true) : ∃ n, Supports q s l t n := by
  have can : Interval.CanFinish q.target t := ⟨post,u,right,hit⟩
  have fit := Interval.back_fits (Interval.back_necessary 0 can)
  obtain ⟨n,norm,mem,ex⟩ := edge_iff.mp actual
  have act := Action.keep_execute ex fit
  refine ⟨n,norm,mem,ex,Interval.prefix_step actual fit,fit,act,
    (EffectSupport.exact_effect ex).mpr fit,Interval.supported ex can,
    fun k => Interval.back_necessary k can,?_⟩
  intro seen fresh
  have reach : GameReach j s := ⟨root,init.1,replay_reach left⟩
  refine ⟨?_,(Frontier.complete_row reach norm mem fresh ex).mpr (.inl can)⟩
  obtain ⟨vs,m,rfl⟩ := List.mem_map.mp mem
  exact Action.rows_iff.mpr ⟨m,fresh,act⟩

/-- 所有坐标来源于原串和同一标签串的指定切分。反向不把相容当成已经命中。 -/
theorem split_iff (w : String) :
    OriginalHistory q w (pre ++ l :: post) ↔
      ∃ j root s t u n, Json.parse w = .ok j ∧ Start q j root ∧
        replay Round.program root pre = .ok s ∧ Supports q s l t n ∧
        replay Round.program t post = .ok u ∧ exactView q.target u = true := by
  constructor
  · rintro ⟨j,r,u,h,init,run,view⟩
    rw [replay_add] at run
    cases left : replay Round.program r pre with
    | error => rw [left] at run; contradiction
    | ok s =>
      rw [left] at run
      change replay Round.program s (l :: post) = .ok u at run
      rw [replay] at run
      cases edge : step Round.program s l with
      | error => rw [edge] at run; contradiction
      | ok t =>
        rw [edge] at run
        change replay Round.program t post = .ok u at run
        obtain ⟨n,both⟩ := from_step init left edge run view
        exact ⟨_,_,_,_,_,_,h,init,left,both,run,view⟩
  · rintro ⟨j,r,s,t,u,n,h,init,left,both,right,view⟩
    refine ⟨_,_,_,h,init,?_,view⟩
    rw [replay_add,left]
    change replay Round.program s (l :: post) = .ok u
    rw [replay,edge_iff.mpr ⟨n,both.normal,both.source,both.actual⟩]
    exact right

theorem located_address (got : (o.plan.family (atCap o cap)).get i = some j) :
    ∃ p k d, atPage (o.plan.panels (atCap o cap)) i = some (p,k) ∧
      Decoded o.plan.seed p.input (atCap o cap) k d ∧ d.json o.plan.seed p.input = j := by
  unfold Plan.family at got
  rw [← atPage_eq] at got
  cases pos : atPage (o.plan.panels (atCap o cap)) i with
  | none => rw [pos] at got; contradiction
  | some pair =>
    obtain ⟨p,k⟩ := pair
    rw [pos] at got
    change p.candidates.get k = some j at got
    rw [panel_branch (located pos)] at got
    obtain ⟨d,dec,eq⟩ := decode_address got
    exact ⟨p,k,d,rfl,dec,eq⟩

theorem capacity {a g d k} (dec : Decoded a g cap k d) :
    Matching.Valid g.graph g.stock d.sem ∧
    (∀ cut, Matching.strictCut g.graph g.stock cut = false) ∧
    (∀ old, Matching.rejects g.graph g.stock old = false) ∧ g.possible = true := by
  have ok := (g.exact_iff _).mp dec.1
  exact ⟨ok,fun cut => Matching.survives cut ok,fun old => Matching.keeps old ok,g.necessary dec.1⟩

theorem past_exclusion {prev : Query} {w : String} (ext : q.extendsOld prev = true)
    (denied : RawSupport.reject prev (Init.readFields (Json.parse w)) = true) :
    ¬ OriginalHistory q w pre := by
  rintro ⟨j,root,t,read,init,_⟩
  rw [← RawSupport.stable ext,read,RawSupport.original init] at denied
  contradiction

end Joint.Fourth
