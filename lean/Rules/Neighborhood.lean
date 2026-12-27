import Calculus.Book

namespace Rule.Neighborhood
def card := Ty.key "卡"
def area := Ty.key "区域"
def liveTy := Ty.many .seq (.pair card area)
def tag := Ty.pair (.key "模组") (.key "来源")
def param := Ty.pair tag (.pair card liveTy)
def result := Ty.many .bag (.pair tag (.pair card card))

/-- G2。位置只从本次给出的活卡域中取。持有卡不在域内时没有邻居。 -/
def neighbors : Formula :=
  let a := E.first (.var "输入")
  let xs := E.second (.var "输入")
  let b := E.var "b"
  let h := E.var "h"
  let found := E.fold "h" "在场" xs (.b false) (.bin .or (.var "在场")
    (.bin .and (.eq h.first a) (.eq h.second b.second)))
  ⟨"G2.N⁻","输入",.pair card liveTy,.many .seq card,
    .fold "b" "邻" xs (.empty .seq card)
      (.cond (.bin .and (.un .not (.eq a b.first)) found)
        (.cat (.var "邻") (.one .seq b.first)) (.var "邻"))⟩

def body : Formula :=
  let input := E.var "本次"
  let n := E.var "邻居"
  let r := E.pair input.first (.pair input.second.first (.var "目标"))
  ⟨"G12.独处","本次",param,result,
    .bind "邻居" (.call "G2.N⁻" input.second)
      (.cond (.eq n.size (.n 1))
        (.fold "目标" "请求" n (.empty .bag (.pair tag (.pair card card)))
          (.cat (.var "请求") (.one .bag r)))
        (.empty .bag (.pair tag (.pair card card))))⟩

structure Binding where
  scope : String
  source : String
  via : String
  deriving DecidableEq, Lean.ToJson, Lean.FromJson, Repr

def bindings : List Binding :=
  [⟨"BTX+","BTX+.I9","BTX.I8"⟩,⟨"BTX","BTX.I8","FS.I6"⟩,⟨"FS","FS.I6","G12.独处"⟩]

/-- 声明宏仅发出构造值。引式传递原始实参，不改变来源。 -/
def ref (r : Binding) : Formula :=
  ⟨r.source,"实参",param,result,.call r.via (.var "实参")⟩

def instanceRoot (r : Binding) : Formula :=
  ⟨r.source ++ "/能力1","冻结",.pair card liveTy,result,
    .call r.source (.pair (.pair (.key "模组" r.scope) (.key "来源" r.source)) (.var "冻结"))⟩

def library : Library :=
  bindings.map instanceRoot ++ bindings.map ref ++ [body,neighbors]
end Rule.Neighborhood
