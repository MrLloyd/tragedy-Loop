import Protagonist.Casting

/-! Lean 的 Json.obj 用红黑树表示。键值等价的两棵树未必结构相等。
    这里与 Make.branch、Make.cardJson、Make.calendarJson、Make.extras
    使用相同的字段插入顺序。只对正式解码成功的原输入作还原主张。 -/
namespace Joint
open Lean Rule

namespace Canonical

def fields (j : Json) (names : List String) :=
  names.map fun k => (k,Key.fld j k)

def card (c : Json) : Json :=
  let face := Key.fld c "role"
  let role := if face.isNull then Json.null else Json.mkObj (fields face ["front","back"])
  Json.mkObj [("name",Key.fld c "name"),("role",role),("origin",Key.fld c "origin"),
    ("sources",Key.fld c "sources")]

def day (d : Json) : Json :=
  Json.mkObj (fields d ["day","title","note","event","actor"] ++ [("secret",.str "")])

end Canonical

/-- 归空两类私人文字，补全可选附参。数组保留原始顺序、重数和省写。 -/
def eraseText (j : Json) : Json :=
  let ds := (Key.items (Key.fld j "calendar")).map Canonical.day
  let cs := (Key.items (Key.fld j "roster")).map Canonical.card
  let extra := Json.mkObj (Canonical.fields (Key.fld j "extra") (Casting.extras.map Prod.fst))
  let base := Canonical.fields j ["m","seats","talk","special","loops","days"] ++
    [("title",Json.str "")] ++ Canonical.fields j ["y","x"] ++
    ((j.getObjVal? "d").toOption.toList.map fun d => ("d",d))
  Json.mkObj (base ++ [("calendar",toJson ds),("roster",toJson cs),("extra",extra)])

end Joint
