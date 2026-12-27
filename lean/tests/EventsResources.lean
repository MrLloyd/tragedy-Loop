import Rules.Round

/-! G3 冻结资源竞争。局部构盘，选择和提交均调用真实规则表。
    同时核对多名移除者、次序、原始请求与四种收支结果。 -/
open Rule Lean

namespace ResourceTest
open Rule.Casting Rule.Deal

def check (b : Bool) (why : String) : IO Unit := unless b do throw (IO.userError why)
def textValue := V.key "文本"
def cardValue := V.key "卡"
def delta (a k : String) (n : Nat) := V.pair (.pair (.key "位置" a) (.key "种类" k)) (.n n)
def cells (s : Machine.State) (field : String) : IO (List V) := do
  let some (.many .seq _ xs) := s.now.lookup field | throw (IO.userError field)
  return xs

/-- 负测只撤销入账时的冻结余额检查，选择和后续提交保持原状。 -/
def unconditional : Machine.Program :=
  let raw := flat "五项" (f "jointChoice") countT (Round.jointData (v "五项")).first
  let replace := fun (n : Machine.Node) =>
    if n.key = "五强制" then
      {n with effect := {n.effect with patch := n.effect.patch.map fun (k,e) =>
        (k,if k = "adds" then raw else e)}}
    else n
  {Round.program with nodes := Round.program.nodes.map replace}

def scene (seed : Machine.State) (members : List (String × String)) (kind : String) (n : Nat) :=
  let place := V.key "区域" "神社"
  let role := fun (r : String) => V.pair (.key "身份" r) (.null roleT)
  let fields : Row :=
    [("phase",textValue "5"),("m",.key "模组" "MC"),("leader",.just (.key "席" "0")),
     ("loop",.n 1),("day",.n 1),("meter",.just (.n 1)),
     ("x",.many .seq ruleT [.key "规则" "MC.R12"]),
     ("roster",.many .seq castT (members.map fun (a,r) => .pair (cardValue a)
       (.pair (.just (role r)) (.pair (.just place) (.many .seq sourceT []))))),
     ("loc",.many .seq locT (members.map fun (a,_) => .pair (cardValue a) place)),
     ("roleMap",.many .seq ordT (members.map fun (a,r) => .pair (cardValue a) (role r))),
     ("tokens",.many .seq countT [delta "御神木" kind n])]
  let now := fields.foldl (fun r (k,v) => overwrite r k v) seed.now
  {seed with now,pc := .live (.run ⟨"五强制",[]⟩) []}

def exercise (base : Machine.State) (reverse : Bool) (doctors : List String) (kind : String)
    (n : Nat) (expected : List V) : IO Unit := do
  let people := [("御神木","主谋"),("护士","平民")] ++ doctors.map (·,"心理医生")
  let group := if reverse then people.reverse else people
  let before := scene base group kind n
  let args := group.reverse.flatMap fun (name,r) =>
    if name == "御神木" then ["J","护士",kind,";"]
    else if r == "心理医生" then ["J","御神木",";"] else []
  let label := V.pair (textValue "强制") (.many .seq textT (args.map textValue))
  let pending ← IO.ofExcept (Machine.step Round.program before ⟨.pick ["J"],[label]⟩)
  check ((← cells pending "jointChoice").length == doctors.length+1) "原始参数丢失"
  check ((← cells pending "sources").length == doctors.length+1) "来源数错误"
  check ((← cells pending "removes").length == doctors.length+1) "扣项被合并"
  let after ← IO.ofExcept (Machine.step Round.program pending ⟨.auto,[]⟩)
  let finalCells ← cells after "tokens"
  check (V.pack .bag countT finalCells == V.pack .bag countT expected)
    s!"御神木 {kind}×{n}，医生 {doctors}，反序 {reverse}，预期 {repr expected}，实际 {repr finalCells}"
  check (after.log.length == before.log.length+2) "步数错误"
  if !reverse && doctors == ["医生"] && kind == "不安" && n == 1 then
    let bad ← IO.ofExcept (Machine.step unconditional before ⟨.pick ["J"],[label]⟩)
    check ((← cells bad "jointChoice") == (← cells pending "jointChoice")) "负测改动了选项"
    let copied ← IO.ofExcept (Machine.step unconditional bad ⟨.auto,[]⟩)
    check ((← cells copied "tokens") == [delta "护士" "不安" 1]) "负测未命中转入复制"
    IO.println "同一选择撤去余额条件后，负测确实多出护士不安 1。"

def run : IO Unit := do
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "制作")
  let base ← IO.ofExcept (Flow.beginGame Round.program Round.extra rows[0]!)
  let gain := [delta "护士" "不安" 1]
  for order in [false,true] do
    exercise base order ["医生"] "不安" 1 []
    exercise base order ["医生"] "不安" 2 gain
    exercise base order ["医生"] "不安" 3 (delta "御神木" "不安" 1 :: gain)
    exercise base order ["医生"] "护" 1 [delta "护士" "护" 1]
    exercise base order ["医生","男学生"] "不安" 1 []
    exercise base order ["医生","男学生"] "不安" 2 []
    exercise base order ["医生","男学生"] "不安" 3 gain
    exercise base order [] "不安" 1 gain
  IO.println "G3 五强制 16 例通过，保留所有选择和来源，先扣后转，护卫守恒。"
end ResourceTest

def main : IO Unit := ResourceTest.run
