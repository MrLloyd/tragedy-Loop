import Rules.Neighborhood

/-! G8、G10 的区域效果。所有宏产物均为 E 构造值。
    真实发生与仅调用共用同一效果。区域绑定在实例中，求值器不见条文编号。 -/
namespace Rule.Death
open Neighborhood

def cardSeq := Ty.many .seq card
def cardSet := Ty.many .set card
def plotTy := Ty.many .seq (.pair area .nat)
def correctionTy := Ty.many .seq (.pair card (.pair .nat .nat))
def requestTy := Ty.pair .nat (.opt card)
def bagTy := Ty.many .bag requestTy
def boardTy := Ty.pair liveTy (.pair liveTy (.pair plotTy (.pair .bit correctionTy)))
def payloadTy := Ty.pair .nat boardTy
def text := Ty.key "文本"
def seats := Ty.many .seq (.key "席")
def args := Ty.many .seq text
def message := Ty.pair seats (.pair text args)
def messages := Ty.many .seq message
def everyone := E.lit (.many .seq (.key "席") (["J","0","1","2"].map (V.key "席")))
def nothing := E.empty .seq message
def announce (kind : String) (xs : E) : E :=
  .one .seq (.pair everyone (.pair (.key "文本" kind) xs))
def words (xs : List String) : E := .lit (.many .seq text (xs.map (V.key "文本")))

def empty := E.empty .bag requestTy
def loss (source : E) : E := .one .bag (.pair source (.lit (.null card)))
def death (source target : E) : E := .one .bag (.pair source (.un .just target))

def overrideBody : E :=
  let z := E.var "位置"
  let r := E.var "覆盖"
  .cond (.eq r.first z.first.first) r.second (.var "区域")

/-- 入参为一行实际位置和本次事件内的单值覆盖。未提供虚位时保留实际位置。 -/
def location : Formula :=
  let z := E.var "位置"
  ⟨"G8.位置", "位置", .pair (.pair card area) liveTy, area,
    .fold "覆盖" "区域" z.second z.first.second overrideBody⟩

def baseBody : E :=
  .bin .add (.var "总密")
    (.cond (.eq (.first (.var "格")) (.first (.var "盘"))) (.second (.var "格")) (.n 0))

def adjustBody : E :=
  let row := E.var "实物"
  let acc := E.var "两项"
  let input := E.var "盘"
  .cond (.has input.second.first (.pair row.first input.first))
      (.pair (.bin .add acc.first row.second.first) (.bin .add acc.second row.second.second)) acc

def baseCount : E :=
  let input := E.var "盘"
  let p := input.second.second.second.first
  .fold "格" "总密" p (.n 0) baseBody

def correctionCount : E :=
  let input := E.var "盘"
  let mods := input.second.second.second.second
  .fold "实物" "两项" mods.second (.pair (.n 0) (.n 0)) adjustBody

/-- LL.R2 只对实际在场者计希望和绝望，同批先求总和，再截零。 -/
def plot : Formula :=
  let mods := E.second (.second (.second (.second (.var "盘"))))
  ⟨"G2.版图密谋","盘",.pair area boardTy,.nat,
    .cond mods.first (.bind "修正" correctionCount
      (.bin .sub (.bin .add baseCount (.first (.var "修正"))) (.second (.var "修正")))) baseCount⟩

def gatherBody : E :=
  let input := E.var "目标"
  let a := E.var "活卡"
  let here := E.call location.key (.pair a input.second.second.second)
  .cond (.eq here input.first)
    (.cat (.var "请求") (.one .seq (.pair input.second.first (.un .just a.first)))) (.var "请求")

def gather : Formula :=
  ⟨"G10.在区","目标",.pair area (.pair .nat (.pair liveTy liveTy)),.many .seq requestTy,
    .fold "活卡" "请求" (.first (.second (.second (.var "目标"))))
      (.empty .seq requestTy) gatherBody⟩

def level : Formula :=
  let input := E.var "分层"
  let r := input.first
  let noneHere := E.empty .seq requestTy
  let hero := E.one .seq (.pair input.second.first (.lit (.null card)))
  ⟨"G10.阈值","分层",.pair .nat (.pair .nat (.many .seq requestTy)),bagTy,
    .un (.cast .bag) (.cat (.cond (.bin .le (.n 1) r) input.second.second noneHere)
      (.cond (.bin .le (.n 2) r) hero noneHere))⟩

/-- 阈值、来源、有效密谋、每张卡的事件位置及主人公请求均可在表达中展开。 -/
def areaEffect : Formula :=
  let input := E.var "绑定"
  let z := input.first
  let source := input.second.first
  let board := input.second.second
  let cards := E.call gather.key (.pair z (.pair source (.pair board.first board.second.first)))
  ⟨"G10.区域","绑定",.pair area payloadTy, bagTy,
    .call level.key (.pair (.call plot.key (.pair z board)) (.pair source cards))⟩

structure Binding where
  key : String
  title : String
  zone : String
  deriving DecidableEq, Repr, Lean.ToJson, Lean.FromJson

def bindings : List Binding :=
  [⟨"FS.E2","医院事故","医院"⟩, ⟨"BTX.E2","医院事故","医院"⟩,
   ⟨"BTX+.E2","医院事故","医院"⟩, ⟨"MZ.E4","医院事故","医院"⟩,
   ⟨"MC.E4","医院事故","医院"⟩, ⟨"MC.E7","恐怖袭击","都市"⟩,
   ⟨"WM.E2","医院事故","医院"⟩, ⟨"AHR.E2","医院事故","医院"⟩,
   ⟨"LL.E3","医院事故","医院"⟩]

def effect (b : Binding) : Formula :=
  ⟨b.key ++ "/效果","批",payloadTy,bagTy,
   .call areaEffect.key (.pair (.key "区域" b.zone) (.var "批"))⟩

/-- 第一位表示仅调用，第二位是真实发生判定的结果。真实入口给公告及发生增量。
    无现象须等提交和后续处理完再看公开变化。 -/
def entry (b : Binding) : Formula :=
  let input := E.var "入口"
  let called := input.first
  let occurred := input.second.first
  ⟨b.key ++ "/入口","入口",.pair .bit (.pair .bit payloadTy),
    .pair bagTy (.pair .nat messages),
    .pair (.cond (.bin .or called occurred) (.call (effect b).key input.second.second) empty)
      (.pair (.cond (.bin .and (.un .not called) occurred) (.n 1) (.n 0))
        (.cond called nothing
          (announce "事件" (.cond occurred (words [b.title,"发生"]) (words [b.title,"未发生"])))))⟩

def package (bs : List Binding) : Library :=
  bs.map entry ++ bs.map effect ++ [areaEffect,level,gather,location,plot]

def library : Library := package bindings

end Rule.Death
