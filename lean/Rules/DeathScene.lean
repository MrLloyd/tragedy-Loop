import Rules.DeathBatch

namespace Rule.Death
open Neighborhood

def say (x : E) := E.one .seq (.un .text x)
def privateJ (kind : String) (xs : E) : E :=
  .one .seq (.pair (.one .seq (.key "席" "J")) (.pair (.key "文本" kind) xs))

/-- 仅含公开差分。死因、替代链、来源和被防止的请求均不进此式。
    输入依次为实际在场者、当前提交结果和批前是否已有主死要求。 -/
def delta : Formula :=
  let input := E.var "差分"
  let changes := input.second.first
  let hero := E.bin .and changes.second.second (.un .not input.second.second)
  let a := E.var "卡"
  let row := E.var "位置"
  let guards := E.fold "卡" "实物" (.un (.cast .seq) changes.second.first) (.empty .seq text)
    (.cat (.var "实物") (.cat (words ["实物"]) (.cat (say a) (words ["护","=","撤下",";"]))))
  let lines := E.fold "卡" "累计" (.un (.cast .seq) changes.first) guards
    (.fold "位置" "已见" input.first (.var "累计")
      (.cond (.eq a row.first)
        (.cat (.var "已见") (.cat (words ["角色"]) (.cat (say a) (.cat (words ["="])
          (.cat (say row.second) (words ["死",";"]))))))
        (.var "已见")))
  ⟨"F4.死亡差分","差分",.pair liveTy (.pair changesTy .bit),messages,
   .bind "公告" lines (.cat
     (.cond (.eq (.size (.var "公告")) (.n 0)) nothing (announce "盘面" (.var "公告")))
     (.cond hero (announce "主人公死亡" (.empty .seq text)) nothing))⟩

/-- 实际发生时向 J 记录日期、实例发生序号和当事人。本次调用不取得真实发生记录。 -/
def evidence : Formula :=
  let input := E.var "记录"
  let names := E.fold "当事人" "姓名" input.second.second.second (.empty .seq text)
    (.cat (.var "姓名") (say (.var "当事人")))
  ⟨"G8.发生依据","记录",.pair (.key "事件") (.pair .nat (.pair .nat cardSeq)),messages,
    privateJ "发生依据" (.cat (say input.first) (.cat (say input.second.first)
      (.cat (say (.bin .add input.second.second.first (.n 1))) names)))⟩

/-- 独立阶段的组合入口。只有在已知该效果没有别的即时后续时才可直接把
    本批公开变化作为整个效果的 χ。其他情况由 G8 在来源尾之后调用本式。 -/
def phenomenon : Formula :=
  let x := E.var "效果尾"
  let report := E.bin .and x.first (.un .not x.second.first)
  ⟨"G8.无现象","效果尾",.pair .bit (.pair .bit text),messages,
   .cond report (announce "无现象" (.one .seq x.second.second)) nothing⟩

/-- G8 的位置覆盖只作用于当事人。双胞胎优先于仙人，远方保持原位。 -/
def virtualLocation : Formula :=
  let x := E.var "当事人"
  let a := x.first.first
  let z := x.first.second
  let twins := x.second.first
  let hermit := E.bin .and (.eq a (.key "卡" "仙人")) x.second.second
  let row := E.var "映射"
  let square := Ty.pair area (.pair area area)
  let changes := E.lit (.many .seq square
    ([("医院","学校","神社"),("神社","都市","学校"),
      ("学校","医院","都市"),("都市","神社","医院")].map fun (src,d,cw) =>
        V.pair (.key "区域" src) (.pair (.key "区域" d) (.key "区域" cw))))
  let dest := E.cond twins row.second.first row.second.second
  ⟨"G8.虚位","当事人",.pair rowTy (.pair .bit .bit),liveTy,
    .fold "映射" "虚位" changes (.empty .seq rowTy)
      (.cond (.bin .and (.eq row.first z) (.bin .or twins hermit))
        (.one .seq (.pair a dest)) (.var "虚位"))⟩

/-- 当次效果的完整入参仅保留一份实际位置。保护域也从这份冻结值读取。
    输入由来源、G10 盘、保护字段、旧主死位组成。 -/
def defenseTy := Ty.pair cardSet (.pair cardSet (.pair guardTy .bit))
def sceneTy := Ty.pair payloadTy (.pair defenseTy .bit)
def sceneResult := Ty.pair bagTy (.pair changesTy messages)

def scene (b : Binding) : Formula :=
  let x := E.var "现场"
  let live := x.first.second.first
  let rs := E.var "请求"
  let result := E.var "联合"
  ⟨b.key ++ "/联合","现场",sceneTy,sceneResult,
    .bind "请求" (.call (effect b).key x.first)
      (.bind "联合" (.call resolve.key (.pair (.pair live x.second.first) rs))
        (.pair rs (.pair result (.call delta.key (.pair live (.pair result x.second.second))))))⟩

def scenePackage (bs : List Binding) : Library :=
  bs.map scene ++ [delta,evidence,phenomenon,virtualLocation] ++ batchLibrary ++ package bs

def scenes : Library := scenePackage bindings

def approved (candidate : Library) : Bool := decide (candidate = scenes)

theorem approved_exact (candidate : Library) :
    approved candidate ↔ candidate = scenes := by simp [approved]

end Rule.Death
