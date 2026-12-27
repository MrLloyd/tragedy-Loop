import Rules.CastingLayout
open Lean
namespace Rule.Casting

/-! 此处只处理字段形状。配置选择、附参适用条件与缺值决策均留给制作表达。 -/
private def keys (j : Json) (required optional : List String) : Result Unit := do
  let .ok obj := j.getObj? | throw "冲突 类型"
  let ks := obj.fold (fun acc k _ => k :: acc) ([] : List String)
  if ks.any fun k => !required.contains k && !optional.contains k then throw "范围外"
  for k in required do
    if !ks.contains k then throw ("缺输入 " ++ k)

private def scalar (t : Ty) (j : Json) (label : String) : Result V := do
  match t with
  | .key sort =>
    let .str s := j | throw ("冲突 " ++ label)
    return .key sort s
  | .nat =>
    let .ok n := j.getNat? | throw ("冲突 " ++ label)
    return .n n
  | _ => throw ("传输类型 " ++ label)

private def fld (j : Json) (k : String) (t : Ty) : Result V := do
  let .ok x := j.getObjVal? k | throw ("缺输入 " ++ k)
  scalar t x k

private def opt (j : Json) (k : String) (t : Ty) : Result V := do
  match j.getObjVal? k with
  | .ok .null | .error _ => return .null t
  | .ok x => return .just (← scalar t x k)

private def array (j : Json) (k : String) : Result (List Json) := do
  let .ok (.arr a) := j.getObjVal? k | throw ("冲突 " ++ k)
  return a.toList

private def readDay (j : Json) : Result V := do
  keys j ["day","title","note","event","actor","secret"] []
  return .pair (← fld j "day" .nat) (.pair (← fld j "title" textT) (.pair (← fld j "note" textT)
    (.pair (← fld j "event" eventT) (.pair (← fld j "actor" actorT) (← fld j "secret" textT)))))

private def readCard (j : Json) : Result V := do
  keys j ["name","role","origin","sources"] []
  let role ← match j.getObjVal? "role" with
    | .ok .null => pure (V.null faceT)
    | .ok r => do
      keys r ["front","back"] []
      pure (V.just (.pair (← fld r "front" roleT) (← opt r "back" roleT)))
    | .error _ => throw "缺输入 role"
  let ss ← (← array j "sources").mapM fun pair => do
    let .arr #[k,n] := pair | throw "冲突 sources"
    pure (V.pair (← scalar ruleT k "sources") (← scalar .nat n "sources"))
  return .pair (← fld j "name" cardT) (.pair role (.pair (← opt j "origin" areaT) (.many .seq sourceT ss)))

def decode (j : Json) : Result Row := do
  keys j ["m","seats","talk","special","loops","days","calendar","title","y","x","roster","extra"] ["d"]
  let .ok raw := j.getObjVal? "extra" | throw "缺输入 extra"
  keys raw [] (extras.map Prod.fst)
  let xs ← (← array j "x").mapM fun a => scalar ruleT a "x"
  let ds ← (← array j "calendar").mapM readDay
  let cards ← (← array j "roster").mapM readCard
  let other ← extras.mapM fun (k,t) => do pure ("extra." ++ k, ← opt raw k t)
  let first : Row :=
    [("m", ← fld j "m" scopeT),("seats", ← fld j "seats" .nat),("talk", ← fld j "talk" .nat),
     ("special", ← fld j "special" textT),("loops", ← fld j "loops" .nat),("days", ← fld j "days" .nat),
     ("calendar",.many .seq dayT ds),("d", ← opt j "d" .nat),("dProvided",.b (j.getObjVal? "d").toOption.isSome),
     ("title", ← fld j "title" textT),("y", ← fld j "y" ruleT),("x",.many .seq ruleT xs),
     ("roster",.many .seq castT cards)]
  return first ++ other

end Rule.Casting
