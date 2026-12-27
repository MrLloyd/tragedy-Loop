import Rules.DealSafetyPlaying

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost Machine

def ZoneLayout (σ : Schema) := ∃ d, σ.find? (·.name == "zones") = some d ∧
  d.ty = .many .seq entryT

theorem actual_zones {σ s} (layout : ZoneLayout σ) (full : Complete σ (snapshot s)) :
    ∃ xs, Holds (snapshot s) xs := by
  obtain ⟨d,find,ty⟩ := layout
  obtain ⟨_,look,ok⟩ := full.1 _ _ find
  rw [ty] at ok
  obtain ⟨_,rfl,good⟩ := typed_many ok
  obtain ⟨xs,rfl⟩ := decode_entries good
  exact ⟨xs,look⟩

theorem visible_zones {σ pt s xs} (held : Holds s xs)
    (visible : grant σ pt .now "zones" = some (.many .seq entryT)) :
    Holds (restrict σ pt s) xs := by
  simp only [Holds,restrict,visible_lookup visible]
  exact held

theorem active_checked {p s f n} (verified : verify p = .ok ())
    (active : guards p s f = [n]) : ∃ layout, Checked p n layout := by
  apply verify_checked verified
  exact (List.mem_filter.mp (List.mem_filter.mp
    (show n ∈ guards p s f by simp [active])).1).1

theorem place_step {p s frame tail xs key nextKey phase who owner waiting prior}
    (verified : verify p = .ok ()) (full : Complete p.schema (snapshot s))
    (links : PlaceLinks p.library) (layout : ZoneLayout p.schema)
    (visible : grant p.schema 20 .now "zones" = some (.many .seq entryT))
    (pc : s.pc = .live (.run frame) tail)
    (active : guards p s frame = [Round.placeAt key nextKey phase who])
    (held : Holds (snapshot s) xs)
    (chosen : eval p.library (restrict p.schema 20 (snapshot s)) frame.env who =
      .ok (.key "席" owner))
    (daily : Daily xs (owner::waiting) prior) (within : prior ≤ 2)
    (different : owner ∉ waiting) :
    Progress p s ∧ ∀ l u, step p s l = .ok u →
      u.pc = .live (.run ⟨nextKey,[]⟩) tail ∧
      ∃ ys, Holds (snapshot u) ys ∧ Daily ys waiting (prior + if owner = "J" then 0 else 1) := by
  have view := visible_zones held visible
  obtain ⟨stock,early⟩ := daily_lower daily within
  obtain ⟨_,check⟩ := active_checked verified active
  refine ⟨step_progress verified full (place_ready check full links.1 pc active view chosen stock early),?_⟩
  intro l u edge
  obtain ⟨n,node,_,stack,offered,mem,exec⟩ := active_step verified full pc active edge
  obtain ⟨g,out,env,hit,transfer⟩ := exit_used exec
  rw [node] at hit
  change (g,out) ∈ [(.b true,Flow.jump nextKey)] at hit
  rw [List.mem_singleton] at hit
  cases hit
  rw [stack] at transfer
  constructor
  · cases h : u.pc <;> rw [h] at transfer <;> cases transfer
    rfl
  have inDom := (Domain.accepts_iff _ _).mp (Bool.and_eq_true_iff.mp
    ((accepts_iff _ _).mpr mem)).2
  obtain ⟨left,right,bound,subset,same,single⟩ :=
    chosen_inputs links.1 view chosen offered inDom
  obtain ⟨lib,value,eval,now⟩ := placed_value exec bound links.2
    (by rw [node]; rfl) (by rw [node]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [node] at eval
  obtain ⟨ys,after⟩ := actual_zones layout (step_complete full edge)
  have eq : value = .many .seq entryT (ys.map Token.value) :=
    Option.some.inj (now.symm.trans after)
  subst value
  exact ⟨ys,after,daily_after daily different subset single (place_along view same eval)⟩

end Rule.Deal.Evidence
