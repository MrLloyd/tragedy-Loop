import Protagonist.CastWireDecoded
import Protagonist.CastWireCopy

/-! 同一原地址的三种部分行与每张已获配卡均直接取自正式解析。
    仅用高低位地址及成功的 Casting.parse，不预设载入、查找或拷贝成功。 -/
namespace Joint.CastWire
open Rule CastStage SlotRelation

theorem support {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {r : Row}
    (dec : Decoded s g cap i d) (legal : Casting.parse (d.json s g) = .ok r) :
    CastSupport s g d r ∧ Contains (dated s g d.ordered) r := by
  obtain ⟨wire,valid⟩ := (Casting.legal_iff _ _).mp legal
  have row := decoded_row dec wire
  subst r
  have cal := dated_sub s g d
  exact ⟨⟨valid,view_contains (known_sub s g d),view_contains cal,
    view_contains (fixed_sub s g d),fun _ mem => actual_presence dec valid mem⟩,cal⟩

end Joint.CastWire
