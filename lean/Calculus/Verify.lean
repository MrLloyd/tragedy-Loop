import Calculus.Laws
namespace Rule.Machine

def expect (p : Program) (n : Node) (env : Layout) (label : String) (x : E) (t : Ty) :
    Result Unit := do
  let s ← infer p.schema n.point p.library env (n.key ++ "/" ++ label) x
  if s != t then throw (n.key ++ "/" ++ label ++ " 需 " ++ reprStr t ++ " 得 " ++ reprStr s)

def itemTy (p : Program) (n : Node) (e : E) : Result Ty := do
  let .many .seq t ← infer p.schema n.point p.library [] (n.key ++ "/域") e
    | throw (n.key ++ " 非有序域")
  return t

def inputEnv (p : Program) (n : Node) : Result Layout := do
  let test := expect p n []
  match n.offer with
  | .auto => return []
  | .select who xs =>
    test "控制者" who groupT
    return [("输入", ← itemTy p n xs)]
  | .draw xs => return [("输入", ← itemTy p n xs)]
  | .matchRows who width left right =>
    test "控制者" who groupT
    test "宽度" width .nat
    return [("左列",.many .seq (← itemTy p n left)),("右列",.many .seq (← itemTy p n right))]
  | .words who width xs =>
    test "控制者" who groupT
    test "宽度" width .nat
    return [("输入",.many .seq (← itemTy p n xs))]

def destination (p : Program) (name : String) (f : Control.Frame) : Result Unit := do
  if !p.nodes.any (·.key == f.address) then throw (name ++ " 悬空续点 " ++ f.address)
  if !f.env.isEmpty then throw (name ++ " 续点形参未声明")

def verifyNode (p : Program) (n : Node) : Result Unit := do
  expect p n [] "守卫" n.guard .bit
  expect p n [] "讨论席" n.talk groupT
  let env ← inputEnv p n
  expect p n env "消息" n.effect.messages outputT
  expect p n [("原消息",outputT)] "分席" p.publish outputT
  if ¬(n.effect.patch.map Prod.fst).Nodup then throw (n.key ++ " 重复写")
  if ¬(n.effect.pre.map Prod.fst).Nodup then throw (n.key ++ " 前置重复写")
  for (k,x) in n.effect.pre ++ n.effect.patch do
    let t ← need (n.key ++ " 越权写 " ++ k) (allow p.schema n.point k)
    expect p n env k x t
  if n.effect.exits.isEmpty then throw (n.key ++ " 没有出口")
  for (g,exit) in n.effect.exits do
    expect p n env "出口守卫" g .bit
    match exit with
    | .push b =>
      for w in b.push [] do
        match w with
        | .run f => destination p n.key f
        | .resume x y => destination p n.key x; destination p n.key y
        | .together f fs => for x in f::fs do destination p n.key x
    | .pop => pure ()
    | .ret cut => expect p n env "中断" cut .bit
    | .endGame wins => expect p n env "胜者" wins groupT

def verify (p : Program) : Result Unit := do
  for pt in (p.nodes.map Node.point).eraseDups do
    Book.audit ⟨p.schema,pt,p.library⟩
  p.nodes.forM (verifyNode p)

end Rule.Machine
