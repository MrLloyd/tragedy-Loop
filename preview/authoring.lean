import Rules.Protocol
import Rules.Casting

/-! 编辑器目录生成。只枚举输入和转录结果，身份槽完全由 F2.槽 给出。 -/
open Rule Rule.Casting Lean

namespace Authoring
def values : V → IO (List V)
  | .many .seq _ xs => pure xs
  | _ => throw (IO.userError "目录应为序列")

def run (input : Row) (e : E) : IO V :=
  IO.ofExcept (Rule.eval Casting.library ⟨input,[],[],[]⟩ [] e)

def selections : List V → List (List V)
  | [] => []
  | x :: xs => [x] :: xs.map (fun y => [x,y]) ++ selections xs

def emit (j : Json) := IO.println j.compress

def collectModule (m : V) : IO Unit := do
  let base : Row := [("m",m),("roster",.many .seq castT [])]
  let rs ← run base rules
  emit (Json.mkObj [("module",Protocol.render m),("rules",Protocol.render rs),
    ("events",Protocol.render (← run base incidents)),("roles",Protocol.render (← run base identities))])
  let mut ys := []
  let mut xs := []
  for r in ← values rs do
    let .pair _ (.pair id (.pair (.b y) _)) := r | throw (IO.userError "规则行")
    if y then ys := ys ++ [id] else xs := xs ++ [id]
  let some b := conditions.lookup "b" | throw (IO.userError "未定义制作参数 b")
  for y in ys do
    for x in selections xs do
      let selected := ("y",y) :: ("x",.many .seq ruleT x) :: base
      unless (← run selected selectionOK) == .b true do continue
      let usesB := (← run selected b) == .b true
      let usesAdded := (← run selected needsAdded) == .b true
      -- F2.2 与 F2.3 的有限附参域，空项保留给未填完的草稿。
      let bs := if usesB then [0,1,2].map (fun n => V.just (.n n)) else [V.null .nat]
      let options := if usesAdded then ["杀手","主谋","因果残片"] else []
      let adds := V.null roleT :: options.map (fun s => V.just (.key "身份" s))
      for count in bs do
        for added in adds do
          let row := ("extra.b",count) :: ("extra.added",added) :: selected
          let answer ← run row Casting.slots
          if x.length > 1 then
            let swapped := overwrite row "x" (.many .seq ruleT x.reverse)
            unless (← run swapped Casting.slots) == answer do
              throw (IO.userError "身份槽受 X 次序影响，不能共用目录行")
          emit (Json.mkObj [("module",Protocol.render m),("selected",toJson ((y::x).map Protocol.render)),
            ("b",Protocol.render count),("added",Protocol.render added),("slots",Protocol.render answer)])
end Authoring

def main (args : List String) : IO Unit := do
  IO.ofExcept (Rule.check Casting.schema 0 Casting.library)
  let mut cards := #[]
  let mut derived : List V := []
  for row in ← Authoring.values Constants.characters do
    let .pair name (.pair origins _) := row | throw (IO.userError "角色行")
    let base := V.pair name (.pair (.null faceT) (.pair (.just (.key "区域" "")) (.many .seq sourceT [])))
    let one : Row := [("roster",.many .seq castT [base])]
    -- 单张制作卡按 F1.C 引入的额外实体不能作为另一张制作卡。
    for member in ← Authoring.values (← Authoring.run one entities) do
      if member != name then derived := member :: derived
    let needsRole ← Authoring.run one missingCard
    let assignable ← Authoring.run [] (ordinary (.lit base))
    cards := cards.push (Json.mkObj [("name",Protocol.render name),("origins",Protocol.render origins),
      ("ordinary",Protocol.render assignable),("copyOnly",toJson (needsRole == .null problemT))])
  Authoring.emit (Json.mkObj [("boards",Protocol.render Constants.boards),("characters",.arr cards),("derived",toJson (derived.map Protocol.render)),
    ("common",Protocol.render (← Authoring.run [] common))])
  for m in ← Authoring.values Constants.modules do
    if args.isEmpty || args.contains (← IO.ofExcept (Protocol.render m).getStr?) then
      Authoring.collectModule m
