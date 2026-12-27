import Calculus.Book
open Rule Lean
namespace KernelTests

def scope : Schema := [
  ⟨"x",.nat,[(1,.now),(1,.past),(1,.frozen)],[1]⟩,
  ⟨"y",.nat,[(1,.now),(1,.frozen)],[1]⟩,
  ⟨"secret",.bit,[(2,.now)],[]⟩]
def s : Snapshot := ⟨[("x",.n 5),("y",.n 9),("secret",.b true)],[("x",.n 4)],
  [[("x",.n 2)],[("x",.n 1)]],[]⟩
def a : Formula := ⟨"甲","n",.nat,.nat,.bin .add (.var "n") (.field .frozen "x")⟩
def b : Formula := ⟨"乙","n",.nat,.nat,.fold "u" "v" (.field .past "x") (.call "甲" (.var "n"))
  (.bin .add (.var "u") (.var "v"))⟩
def c : Formula := ⟨"丙","n",.nat,.nat,.field .now "x"⟩
def book : Book := ⟨scope,1,[c,b,a]⟩

def must (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError msg)
def get (r : Result α) : IO α := match r with
  | .error e => throw (IO.userError e)
  | .ok v => pure v
def reject (key : String) (r : Result α) : IO Unit := do
  match r with
  | .error e =>
    must ((e.splitOn key).length > 1) ("未定位 " ++ e)
    IO.println ("已拒绝 " ++ e.take 90)
  | .ok _ => throw (IO.userError ("未拒绝 " ++ key))

def tests : IO Unit := do
  let j := toJson book
  let data ← get (Json.parse j.compress)
  let t ← get (decode "测试" data)
  must (t == book) "导出还原"
  let v ← get (query scope 1 t.library s "乙" (.n 1))
  must (v == .n 8) "冻结和历史"
  let u ← get (book.commit s [⟨"x","乙"⟩,⟨"y","丙"⟩] (.n 1))
  must (u.now.lookup "x" == some (.n 8) && u.now.lookup "y" == some (.n 5) &&
    u.past == s.past && u.frozen == s.frozen && u.now.lookup "secret" == some (.b true)) "非同批"
  let cut ← get (s.cut 1)
  must ((← get (query scope 1 t.library cut "乙" (.n 1))) == .n 7) "截回"
  reject "历史越界" (s.cut 3)
  for x in [E.var "丢失",.bin .add (.key "卡" "甲") (.n 3),.call "悬空" (.n 0),
      .call "甲" (.n 0),.field .now "secret",.lit (.many .bag .nat [.b true])] do
    reject "甲" (check scope 1 [{a with body := x}])
  reject "甲" (check scope 1 [a,a])
  reject "甲" (check scope 1 [b,{a with body := .call "乙" (.n 0)}])
  reject "甲" (book.commit s [⟨"secret","甲"⟩] (.n 0))
  reject "重复写" (book.commit s [⟨"x","乙"⟩,⟨"x","甲"⟩] (.n 0))
  for bad in ["callback","unknownOperation","generate","eval"] do
    let j' := (toJson a).setObjVal! "body" (Json.mkObj [(bad,.str "exec")])
    reject "甲" (decode "甲" (j.setObjVal! "library" (.arr #[j'])))
  let poison := (toJson (E.n 1)).setObjVal! "exec" (.str "getState")
  reject "甲" (decode "甲" (j.setObjVal! "library" (.arr #[(toJson a).setObjVal! "body" poison])))
  reject "甲" (check scope 1 [{a with body := .un .text (.b true)}])
  reject "甲" (check scope 1 [{a with body := .bin .joinText (.key "卡" "甲") (.key "文本" "乙")}])
  let many : E := .lit (.many .seq .nat [.n 2,.n 1,.n 2])
  let run := fun e => get (Rule.eval [] s [] e)
  must ((← run (.un .text (.n (2^192)))) == .key "文本" (toString (2^192 : Nat))) "十进制"
  must ((← run (.un .text (.key "席" "1"))) == .key "文本" "1") "键文本"
  for y in ["","乙"] do
    must ((← run (.bin .joinText (.key "文本" "甲") (.key "文本" y))) == .key "文本" ("甲" ++ y)) "文本连接"
  must ((← run (.bin .count (.un (.cast .bag) many) (.n 2))) == .n 2) "重数"
  must ((← run (.un .len (.un (.cast .set) many))) == .n 2) "集合"
  must ((← run (.fold "x" "n" (.empty .seq .nat) (.n 7) (.var "n"))) == .n 7) "空折叠"
  must ((← run (.bin .add (.n (2^192)) (.n 42))) == .n (2^192+42)) "机器字"
  must ((← run (.cat (.one .seq (.n 2)) (.one .seq (.n 1)))) !=
    (← run (.cat (.one .seq (.n 1)) (.one .seq (.n 2))))) "日志次序"
  IO.println s!"表达导出还原、受限同批读写、折叠、重数、顺序通过；具名义务 {t.obligations.length}"
end KernelTests

#print axioms Rule.check_sound
#print axioms Rule.audit_sound
#print axioms Rule.install_frame
#print axioms Rule.read_frame
#print axioms Rule.fold_perm

def main : IO Unit := KernelTests.tests
