import Rules.Priority
open Rule Rule.Priority

def clauseV (id key : String) (level : Nat) (vs : List Bool) (exception := false) : V :=
  .pair (.key "来源" id) (.pair (.key "命题" key)
    (.pair (.n level) (.pair (.b true) (.pair (.b exception) (.pack .set .bit (vs.map V.b))))))

def verify (key : String) (rows : List V) (vs : List Bool) (issues : List String := []) : IO Unit := do
  let expected := V.pair (.pack .set .bit (vs.map V.b)) (.pack .set src (issues.map (V.key "来源")))
  for cs in [rows,rows.reverse,rows.drop 1 ++ rows.take 1] do
    let args := V.pair (.key "命题" key) (.pair (.pack .set .bit [.b true,.b false]) (.many .seq (clause .bit) cs))
    match query [] 0 [permission] ⟨[],[],[],[]⟩ permission.key args with
    | .error e => throw (IO.userError e)
    | .ok v => unless v == expected do throw (IO.userError (key ++ reprStr v))

def main : IO Unit := do
  let r := [clauseV "无视" "允许拒绝" 4 [true],clauseV "默认" "消耗友好" 6 [false]]
  verify "允许拒绝" r [true]
  verify "消耗友好" r [false]
  let s := [clauseV "甲" "k" 1 [false],clauseV "乙" "k" 2 [true],clauseV "丙" "w" 2 [true]]
  verify "k" s [false]
  verify "w" s [true]
  let z := [clauseV "甲" "k" 4 [false],clauseV "乙" "k" 4 [true]]
  verify "k" z [] ["甲","乙"]
  verify "k" (clauseV "例外" "k" 4 [true] true :: z) [true]
  for a in [false,true] do
    for b in [false,true] do
      for c in [false,true] do
        let opts := if a || !c then [false] else if b then [true] else [false,true]
        let x := V.pair (.b a) (.pair (.b b) (.b c))
        let .ok v := query [] 0 [refusal,permission] ⟨[],[],[],[]⟩ refusal.key x
          | throw (IO.userError "拒绝库")
        unless v == .pair (.pack .set .bit (opts.map V.b)) (.many .set src []) do
          throw (IO.userError (reprStr (x,v)))
  IO.println "G1 三组、多键、同层例外与置换通过，G7 八个许可组合通过。"
