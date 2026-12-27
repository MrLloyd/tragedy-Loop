import Inverse.SwapAudit

namespace Inverse.Swap
open Lean Rule

/-- 查找桶只用于定位。即使键碰撞，仍需完整行检查和表达读集证明。 -/
structure Entry where
  row : Row
  result : Result Unit
  correct : result = Casting.validate row

abbrev Cache := Std.HashMap UInt64 Entry
def empty : Cache := {}

private def checkRow (cache : Cache) (c : Json) (probe : UInt64) (r : Row) :
    { value : Result Unit // value = Casting.validate r } × Cache :=
  let direct := fun _ : Unit =>
    let value := Casting.validate r
    (⟨value,rfl⟩,cache.insert (hash c) ⟨r,value,rfl⟩)
  match cache[probe]? with
  | none => direct ()
  | some old =>
    if h : reusable old.row r then
      (⟨old.result,old.correct.trans (validate_eq h)⟩,cache)
    else direct ()

private def flipped (c : Json) : Option UInt64 := do
  let .arr #[a,b] ← (c.getObjVal? "x").toOption | none
  return hash (c.setObjVal! "x" (.arr #[b,a]))

/-- 当前候选保留原有序副线，FS 等不含两条副线的输入直接走原解析器。 -/
def parse (cache : Cache) (c : Json) : Result Row × Cache :=
  match flipped c with
  | none => (Casting.parse c, cache)
  | some probe =>
    match Casting.decode c with
    | .error e => (.error e, cache)
    | .ok r =>
      let (value, next) := checkRow cache c probe r
      (value.val.bind fun _ => .ok r, next)

theorem parse_eq (cache : Cache) (c : Json) : (parse cache c).1 = Casting.parse c := by
  unfold parse
  cases flipped c with
  | none => rfl
  | some probe =>
    unfold Casting.parse
    cases hd : Casting.decode c with
    | error => rfl
    | ok r =>
      change ((checkRow cache c probe r).1.val.bind fun _ => .ok r) = _
      rw [(checkRow cache c probe r).1.property]
      rfl

end Inverse.Swap
