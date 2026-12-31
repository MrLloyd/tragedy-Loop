import Protagonist.CastSelection

/-! 同一 FS 原地址的一份完整分配足以通过全部早期观察点。 -/
namespace Joint.CastStage
open Rule Machine SlotRelation

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {vs : Target} {t : State}

set_option maxHeartbeats 1200000 in
theorem extra_options (dec : Decoded s g cap i d) :
    parameter d.ex "copy" ∈ Plot.alternatives (g.names.contains "模仿犯") none
      (g.names.erase "模仿犯") ∧
    parameter d.ex "territory" ∈ Plot.alternatives (g.names.contains "大人物") none Make.boards := by
  have h := dec.2.2.2.2.2.1
  unfold Make.extras at h
  dsimp only at h
  obtain ⟨⟨n,c,t,z,a,b⟩,pos,eq⟩ := Option.map_eq_some'.mp h
  obtain ⟨_,rest,_⟩ := product_at pos
  obtain ⟨copy,rest,_⟩ := product_at rest
  obtain ⟨_,rest,_⟩ := product_at rest
  obtain ⟨place,_,_⟩ := product_at rest
  rw [← eq]
  have co : c ∈ (if g.names.contains "模仿犯" then (g.names.erase "模仿犯").map some
      else [none]) := List.mem_of_getElem? copy
  have ar : z ∈ (if g.names.contains "大人物" then Make.boards.map some else [none]) :=
    List.mem_of_getElem? place
  simp only [Plot.alternatives,Bool.not_eq_true',Bool.eq_false_iff,ite_not]
  constructor
  · cases c <;> exact co
  · cases z <;> exact ar

theorem forget_choice {flag : Bool} {xs : List String} {a x : Option String}
    (valid : x ∈ Plot.alternatives flag none xs)
    (mem : a ∈ Plot.alternatives flag x xs) :
    a ∈ Plot.alternatives flag none xs := by
  cases flag <;> cases x <;> simp_all [Plot.alternatives]

def assignment (g : Input) (d : Digits) := d.alt ++ named g.sorted d.sem

def FullChoice (g : Input) (d : Digits) (gs : List Plot.Gain) : Prop :=
  ∃ p ∈ Plot.choices g.p.y g.p.x g.names (fronts (assignment g d))
      (parameter d.ex "copy") (parameter d.ex "territory"),
    ∃ es, Plot.Path p p.start gs es

theorem weaken_choice (dec : Decoded s g cap i d)
    {u ds ex} (asked : ModuleSupport.Asked g d u ds ex)
    {p} (full : p ∈ Plot.choices g.p.y g.p.x g.names (fronts (assignment g d))
      (parameter d.ex "copy") (parameter d.ex "territory")) :
    p ∈ Plot.choices g.p.y g.p.x g.names (fronts u)
      (ex.bind (parameter · "copy")) (ex.bind (parameter · "territory")) := by
  obtain ⟨owner,copy,area,r6,roles⟩ := Plot.choices_iff.mp full
  obtain ⟨vc,va⟩ := extra_options dec
  have sub : u ⊆ assignment g d := by
    cases asked with
    | blank => exact List.nil_subset _
    | outside | dated => exact List.subset_append_left _ _
    | more _ h => exact h
  apply Plot.choices_iff.mpr
  refine ⟨owner,?_,?_,r6,fun a ha => roles a (List.map_subset _ sub ha)⟩
  · cases asked <;> first | exact copy | exact forget_choice vc copy
  · cases asked <;> first | exact area | exact forget_choice va area

theorem full_choice_iff (cols : q.target = v :: vs) (fs : q.header.m = "FS")
    (hit : exactView q.target t = true) (dec : Decoded s g cap i d) :
    ObservationSupport g d (Session.observations q) ↔
      Plot.extract (visible t v.seat) = [] ∨
      FullChoice g d (Plot.extract (visible t v.seat)) := by
  have hdr : (ModuleSupport.prepare q).header.m = "FS" := by
    unfold ModuleSupport.prepare
    rw [cols]
    exact fs
  constructor
  · intro h
    have all := h.more (assignment g d) (List.Subset.refl _)
    exact (Plot.keep_exact cols fs hit).mp (Bool.and_eq_true_iff.mp all).2
  · rintro (quiet | ⟨p,mem,es,path⟩)
    · exact quiet_fs cols fs hit quiet _ _
    have pass : ∀ u ds ex, ModuleSupport.Asked g d u ds ex →
        Session.observations q g.p g.names u ds ex = true := by
      intro u ds ex call
      apply Bool.and_eq_true_iff.mpr
      exact ⟨by simp [ModuleSupport.Context.keep,hdr],
        (Plot.keep_exact cols fs hit).mpr (.inr ⟨p,weaken_choice dec call mem,es,path⟩)⟩
    exact ⟨pass _ _ _ .blank,pass _ _ _ .outside,pass _ _ _ .dated,
      fun u sub => pass _ _ _ (.more u sub)⟩

theorem fs_reads_iff {o : Origin} {j : Lean.Json}
    (cols : q.target = v :: vs) (fs : q.header.m = "FS")
    (hit : exactView q.target t = true) :
    Reads o q cap i j ↔
    ∀ page k, atPage (o.plan.panels (atCap o cap)) i = some (page,k) →
      ∀ d, Decoded o.plan.seed page.input (atCap o cap) k d →
        d.json o.plan.seed page.input = j →
        (Plot.extract (visible t v.seat) = [] ∨
          FullChoice page.input d (Plot.extract (visible t v.seat))) := by
  constructor
  · intro read page k atPos d dec val
    exact (full_choice_iff cols fs hit dec).mp (read page k atPos d dec val)
  · intro supply page k atPos d dec val
    exact (full_choice_iff cols fs hit dec).mpr (supply page k atPos d dec val)

end Joint.CastStage
