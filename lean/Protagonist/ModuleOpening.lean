import Protagonist.ModuleAddress

/-! 直接从原地址解码恢复复制与覆面，覆盖四档观察的实际分支。 -/
namespace Joint.ModuleSupport
open Rule Machine CastStage SlotRelation

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}

def Copies (g : Input) :=
  if g.names.contains "模仿犯" then (g.names.erase "模仿犯").map some else [none]

def Covers (s : Seed) (g : Input) :=
  if s.m == "BTX+" && g.p.slots.length < g.cards.length then (g.names.erase "局外人").map some
  else [none]

set_option maxHeartbeats 1000000 in
theorem decoded_extras (dec : Decoded s g cap i d) :
    optionText (some d.ex) "copy" ∈ Copies g ∧ optionText (some d.ex) "t" ∈ Covers s g := by
  have h := dec.2.2.2.2.2.1
  unfold Make.extras at h
  dsimp only at h
  obtain ⟨⟨n,c,t,z,a,b⟩,pos,eq⟩ := Option.map_eq_some'.mp h
  obtain ⟨_,next,_⟩ := product_at pos
  obtain ⟨copy,next,_⟩ := product_at next
  obtain ⟨target,_,_⟩ := product_at next
  rw [← eq]
  have co : c ∈ Copies g := List.mem_of_getElem? copy
  have tg : t ∈ Covers s g := List.mem_of_getElem? target
  constructor
  · cases c <;> exact co
  · cases t <;> exact tg

def fromAddress (s : Seed) (g : Input) (d : Digits)
    (u : Assigned) (ds : Option Make.Calendar) (ex : Option Lean.Json) : Scope :=
  ⟨s.m,g.p,g.names,u,optionText (some d.ex) "copy",optionText (some d.ex) "t",ds,ex⟩

theorem actual_scope (dec : Decoded s g cap i d) {u ds ex} (h : Asked g d u ds ex) :
    fromAddress s g d u ds ex ∈ scopes s.m [g.p] g.names u ds ex := by
  obtain ⟨co,tg⟩ := decoded_extras dec
  let c := optionText (some d.ex) "copy"
  let t := optionText (some d.ex) "t"
  have useCopy : c ∈ (if ex.isSome || !(g.names.contains "模仿犯") then [optionText ex "copy"]
      else (g.names.erase "模仿犯").map some) := by
    cases ex with
    | some j =>
      have h' : j = d.ex := by cases h; rfl
      subst j
      simp [c]
    | none =>
      unfold Copies at co
      cases found : g.names.contains "模仿犯" <;> rw [found] at co <;>
        simpa [c,optionText] using co
  have useTarget : t ∈ (if s.m == "BTX+" && ex.isNone then
      none :: (g.names.erase "局外人").map some else [optionText ex "t"]) := by
    cases ex with
    | some j =>
      have h' : j = d.ex := by cases h; rfl
      subst j
      simp [t]
    | none =>
      unfold Covers at tg
      split at tg
      · rename_i yes
        have plus := (Bool.and_eq_true_iff.mp yes).1
        simp [plus,tg,t]
      · cases found : s.m == "BTX+" <;> simp_all [t,optionText]
  exact List.mem_flatMap.mpr ⟨g.p,List.mem_cons_self,
    List.mem_flatMap.mpr ⟨c,useCopy,List.mem_map.mpr ⟨t,useTarget,rfl⟩⟩⟩

end Joint.ModuleSupport
