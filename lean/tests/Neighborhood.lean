import Rules.Neighborhood
open Rule Rule.Neighborhood Lean

def main : IO Unit := do
  let book : Book := ⟨[],9,library⟩
  let .ok _ := book.audit | throw (IO.userError "库检查未通过")
  let mut cases := #[]
  for r in bindings do
    for a in ["男学生","女学生"] do
      for n in [:3] do
        let name := r.source ++ "/能力1"
        let xs := (a :: ["医生","职员"].take n).map fun x => V.pair (.key "卡" x) (.key "区域" "远方")
        let arg := V.pair (.key "卡" a) (.many .seq (.pair card area)
          (xs ++ [.pair (.key "卡" "教师") (.key "区域" "医院")]))
        match query [] 9 library ⟨[],[],[],[]⟩ name arg with
        | .error e => throw (IO.userError e)
        | .ok v =>
          let t := V.pair (.key "模组" r.scope) (.key "来源" r.source)
          let target := V.pair t (.pair (.key "卡" a) (.key "卡" "医生"))
          unless v == V.many .bag (.pair tag (.pair card card)) (if n = 1 then [target] else []) do
            throw (IO.userError name)
          cases := cases.push (Json.mkObj [("key",toJson name),("input",toJson arg),("out",toJson v)])
  IO.println (Json.mkObj [("book",toJson book),("cases",Json.arr cases)]).compress
