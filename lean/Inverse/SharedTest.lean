import Inverse.OpeningRun

/-! 运行目录为 lean。用真实配置检查缓存实际命中，独立于等价定理。 -/
open Lean Rule Inverse

namespace Inverse.SharedTest

private def get {α} (v : Result α) : IO α :=
  match v with
  | .ok a => pure a
  | .error e => throw (IO.userError e)

private def reverseX (c : Json) : IO Json := do
  let .arr #[a,b] ← get (c.getObjVal? "x") | throw (IO.userError "要求两条副线")
  return c.setObjVal! "x" (.arr #[b,a])

private def checkSwap (c : Json) (valid : Bool) : IO Unit := do
  let d ← reverseX c
  let r ← get (Casting.decode c)
  let s ← get (Casting.decode d)
  let (v,cache) := Swap.parse Swap.empty c
  let (w,next) := Swap.parse cache d
  unless hash c != hash d && cache.size == 1 && next.size == 1 &&
      Swap.reusable r s && v.isOk == valid && w.isOk == valid do
    throw (IO.userError "未复用副线校验")
  match v,w,Casting.parse d with
  | .ok u,.ok t,.ok f =>
    unless u == r && t == s && t == f && Opening.familyKey t != Opening.familyKey u do
      throw (IO.userError "交换后未恢复原始制作")
  | .error i,.error j,.error k =>
    unless i == j && j == k do throw (IO.userError "交换后错误不一致")
  | _,_,_ => throw (IO.userError "交换后校验结果不一致")

private def paths : List Machine.Label :=
  [⟨.pick ["0","1","2"],[.key "席" "0"]⟩,⟨.auto,[]⟩,
   ⟨.draw,[.key "文本" "ABC"]⟩,⟨.auto,[]⟩,⟨.auto,[]⟩]

private def mixed (ll : Json) : IO Unit := do
  let alt := ll.setObjVal! "x" (toJson ["LL.R8","LL.R9"])
  let cs := [ll,alt,← reverseX ll,← reverseX alt]
  let texts := ["{"] ++ cs.map Json.compress ++ [ll.compress]
  let p : Opening.Page := ⟨texts.length,texts,none⟩
  let states ← cs.mapM fun c => get (do Machine.replay Round.program (← start c) paths)
  for a in [Audience.one0, Audience.team] do
    let views ← (cs.zip states).mapM fun (c,s) => get (observeHistory a c s)
    let [v,w,v',w'] := views | throw (IO.userError "缺少观察")
    unless v != w && v == v' && w == w' do throw (IO.userError "希望授予判定有误")
    for h in [v,w] do
      let b ← get (Opening.board a h)
      let xs := Opening.shared a h b p
      let ys := Opening.direct a h b p
      unless Inverse.keys xs == Inverse.keys ys && (Inverse.keys xs).length == 2 &&
          xs.length == (if h == v then 3 else 2) &&
          xs.all (fun hit => hit.isOk) do throw (IO.userError "混合页核验不一致")

#eval show IO Unit from do
  let .arr cs ← get (Json.parse (← IO.FS.readFile "tests/configs.json"))
    | throw (IO.userError "样例格式错误")
  unless Swap.audited && Swap.slotAudit do throw (IO.userError "表达式读取审查失败")
  for m in ["BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"] do
    let some c := cs.find? (fun v => (v.getObjVal? "m").toOption == some (.str m))
      | throw (IO.userError m)
    checkSwap c true
    checkSwap (c.setObjVal! "loops" (toJson 0)) false
    if m == "LL" then mixed c
  IO.println "八模组交换、非法分支、单席与联合授牌混合页通过"

end Inverse.SharedTest
