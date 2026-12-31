import Protagonist.CastWireFields

namespace Joint.CastWire
open Lean Rule CastStage SlotRelation

theorem known_sub (s : Seed) (g : Input) (d : Digits) :
    Contains (known s g.p) (expected s g d) := by
  intro k v h
  simp only [known,Make.fieldRow,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq,or_assoc] at h
  repeat' first | obtain h|h := h | obtain ⟨rfl,rfl⟩ := h | subst v | rfl

theorem dated_sub (s : Seed) (g : Input) (d : Digits) :
    Contains (dated s g d.ordered) (expected s g d) := by
  intro k v h
  rcases List.mem_cons.mp h with eq|mem
  · cases eq; rfl
  · exact known_sub s g d k v mem

theorem fixed_sub (s : Seed) (g : Input) (d : Digits) :
    Contains (fixed s g (d.given g) d.ns d.ordered d.ex) (expected s g d) := by
  intro k v h
  have ex : extraFields d.ex =
      [("extra.t",keyField d.ex "t" "卡"),("extra.copy",keyField d.ex "copy" "卡"),
       ("extra.territory",keyField d.ex "territory" "区域"),("extra.limit",natField d.ex "limit"),
       ("extra.loop",natField d.ex "loop"),("extra.day",natField d.ex "day")] := by
    simp +decide [extraFields,Casting.extras,Casting.cardT,Casting.areaT,Casting.roleT,
      Casting.ruleT,keyField,natField,vKey,vNat]
  rw [fixed,ex,List.mem_append,List.mem_append] at h
  rcases h with (x|h)|h
  · exact known_sub s g d k v x
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    repeat' first | obtain h|h := h | obtain ⟨rfl,rfl⟩ := h | subst v | rfl

end Joint.CastWire
