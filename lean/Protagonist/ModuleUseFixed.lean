import Protagonist.ModuleUseStay

/-! 203 号公开身份来源时，四类有效身份依赖的非实物读面保持不变。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}

open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger Joint.ModuleSupport.Origin
variable {p p' : Panel} {r r' : Row} {xs : List V} {key : Key} {z later ps : V}

structure Fixed (r r' : Row) : Prop where
  loc : r'.lookup "loc" = r.lookup "loc"
  settled : r'.lookup "settledLoc" = r.lookup "settledLoc"
  dead : r'.lookup "dead" = r.lookup "dead"
  meter : r'.lookup "meter" = r.lookup "meter"
  attached : r'.lookup "attached" = r.lookup "attached"

theorem fixed_fields (init : Start q (d.json seed g) root) (pre : Reach Round.program root s)
    (norm : normalize Round.program s = .ok (some n))
    (h : FromStep s n l ms env mid raw old post wire) (point : n.node.point = 203)
    (run : execute Round.program s n l = .ok t)
    (b : Board seed g d s.now p (Source.view (snapshot s)))
    (moves : s.now.lookup "moves" = some (.many .seq locT []))
    (yes : key ∈ reporters) (got : Stamped (Source.view mid) key z later ps) :
    Fixed s.now t.now := by
  obtain ⟨_,rfl⟩ := at_203 init.1 pre norm h point
  have first := entry init pre norm point b moves
  refine ⟨?_,Rule.Progress.kept_field run (by rw [first];decide +kernel),
    Rule.Progress.kept_field run (by rw [first];decide +kernel),
    Rule.Progress.kept_field run (by rw [first];decide +kernel),?_⟩
  · obtain ⟨_,seen,ty⟩ := b.full "loc" _ rfl
    obtain ⟨xs,rfl,_⟩ := typed_many ty
    have permit : grant Round.program.schema 310 .now "moves" = some (seqT locT) := by decide +kernel
    have none : (Source.view (snapshot s)).now.lookup "moves" = some (.many .seq locT []) :=
      (visible_lookup permit _).trans moves
    obtain ⟨_,write,eq⟩ := Delta.patch_at h run (k:="loc") (x:=fixedMove)
      (Agree.containsWrite_mem (by rw [first];decide +kernel))
    rw [plain_location b seen none yes got write] at eq
    exact eq.trans seen.symm
  · obtain ⟨_,seen,_⟩ := b.full "attached" _ rfl
    obtain ⟨_,write,eq⟩ := Delta.patch_at h run (k:="attached") (x:=withoutCurse)
      (Agree.containsWrite_mem (by rw [first];decide +kernel))
    rcases Rule.Progress.or_cond write with ⟨bad,_⟩|⟨_,same⟩
    · have tag : eval Round.program.library (Source.view (snapshot s)) env Friendly.active.first =
          .ok (holder key) := by rw [E.first,eval.eq_4,got.active];rfl
      exact False.elim ((by decide : ∀ k ∈ reporters, k ≠ ("幻想",2)) _ yes (approval_key tag bad))
    rw [field_now (b.attached.trans seen)] at same
    cases same
    exact eq.trans seen.symm

theorem Fixed.rack (f : Fixed r r') (x : Delta.Supplies r p) (y : Delta.Supplies r' p') :
    (p'.attached.lookup a).isSome = (p.attached.lookup a).isSome := by
  have value {s : Panel} (h : Delta.Positive s) :
      (s.attached.lookup a).isSome = true ↔ 0 < (s.attached.lookup a).getD 0 := by
    cases val : s.attached.lookup a with
    | none => simp
    | some n =>
      have inList : (a,n) ∈ s.attached := by
        obtain ⟨l,u,eq,_⟩ := List.lookup_eq_some_iff.mp val
        simp [eq]
      exact iff_of_true rfl (h.2.positive _ inList)
  apply Bool.eq_iff_iff.mpr
  rw [value y.positive,value x.positive,x.attached,y.attached,Delta.hosts,Delta.hosts,
    Invariant.items,Invariant.items,f.attached]

theorem Fixed.source (f : Fixed r r') (x : Delta.Sites r p) (y : Delta.Sites r' p') :
    p'.dead.contains a = p.dead.contains a ∧ p'.live a = p.live a ∧
      (a ∈ p'.living ↔ a ∈ p.living) := by
  have dead : p'.dead.contains a = p.dead.contains a := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.contains_iff_mem,y.dead,x.dead,
      Invariant.items,Invariant.items,f.dead]
  have place : ∀ z, Plot.ShownAt r' a z ↔ Plot.ShownAt r a z := by
    intro z
    simp only [Plot.ShownAt,Plot.shown,Invariant.items,f.loc,f.settled]
  refine ⟨dead,?_,?_⟩
  · have eq : p'.places.lookup a = p.places.lookup a := by
      cases e : p'.places.lookup a with
      | some z => exact ((x.places _ _).mpr ((place z).mp ((y.places _ _).mp e))).symm
      | none =>
        cases e' : p.places.lookup a with
        | none => rfl
        | some z => exact False.elim (by
            have := (y.places _ _).mpr ((place z).mpr ((x.places _ _).mp e'))
            rw [e] at this
            contradiction)
    rw [Panel.live,Panel.live,dead,Panel.zone,Panel.zone,eq]
  · simp only [y.living,x.living,place,Invariant.items,f.dead]

theorem Fixed.current (f : Fixed r r') (x : Delta.Supplies r p) (y : Delta.Supplies r' p')
    (u : Delta.Sites r p) (v : Delta.Sites r' p')
    (z : Ledger.Ready r) (w : Ledger.Ready r')
    (c : Scope) (base : Slot)
    (uneasy : p'.uneasy a = p.uneasy a)
    (guard : "AHR.R10" ∈ c.plan.x → ∀ k, p'.count a k = p.count a k) :
    c.current p' a base = c.current p a base := by
  obtain ⟨dead,live,_⟩ := f.source (a:=a) u v
  have meter : p'.meter = p.meter := by rw [x.meter,y.meter,Delta.gauge,Delta.gauge,f.meter]
  have same := f.rack (a:=a) x y
  by_cases h : "AHR.R10" ∈ c.plan.x
  · have eq : p'.variety a = p.variety a := by
      rw [Real.number_varieties w y,Real.number_varieties z x]
      simp only [guard h]
    simp only [Scope.current,Scope.dealt,meter,same,eq,uneasy,dead,live]
  · have no : c.plan.x.contains "AHR.R10" = false := by simp [h]
    simp only [Scope.current,Scope.dealt,meter,same,uneasy,dead,live,no,Bool.false_and]

end Joint.ModuleSupport.Notice.Use
