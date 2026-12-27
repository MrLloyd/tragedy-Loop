import Rules.Death

namespace Rule.Death
open Neighborhood

/-- 冻结盘。实位、额外受保护者、不死、护卫袋、军人位。
    主人公由空目标表示，卡目标保留来源号和重复请求。 -/
def guardTy := Ty.many .bag card
def protectionTy := Ty.pair liveTy (.pair cardSet (.pair cardSet (.pair guardTy .bit)))
def incomingTy := Ty.pair protectionTy bagTy
def changesTy := Ty.pair cardSet (.pair guardTy .bit)
def rowTy := Ty.pair card area
def servant := E.key "卡" "从者"

def substitutions : Formula :=
  let input := E.var "保护"
  let loc := E.var "行"
  let a := loc.first
  let eligible := E.bin .or (.has input.second.first a)
    (.bin .or (.eq a (.key "卡" "大小姐")) (.eq a (.key "卡" "大人物")))
  let coLocated := E.has input.first (.pair servant loc.second)
  let ok := E.bin .and (.un .not (.eq a servant)) (.bin .and eligible coLocated)
  ⟨"G3.替死域","保护",protectionTy,cardSet,
    .fold "行" "同区保护" input.first (.empty .set card)
      (.cond ok (.cat (.var "同区保护") (.one .set a)) (.var "同区保护"))⟩

def tallyBody := E.bin .add (.var "重数")
  (.cond (.eq (.second (.var "请求")) (.second (.var "求和"))) (.n 1) (.n 0))

/-- 按目标求重数。只能在收集完全部来源后丢弃来源坐标。 -/
def countByTarget : Formula :=
  let input := E.var "求和"
  ⟨"G3.死亡重数","求和",.pair bagTy (.opt card),.nat,
    .fold "请求" "重数" (.un (.cast .seq) input.first) (.n 0) tallyBody⟩

/-- 给出不死修正、护卫消费、剩余伤害。消耗取原数和伤害量的较小值。 -/
def mitigate : Formula :=
  let input := E.var "伤害"
  let immune := input.first
  let guards := input.second.first
  let damage := input.second.second
  let n := E.var "计"
  let debit := E.bin .sub guards (.bin .sub guards n)
  ⟨"G3.护卫","伤害",.pair .bit (.pair .nat .nat),.pair .nat .nat,
    .bind "计" (.cond immune (.n 0) damage)
      (.pair debit (.bin .sub n debit))⟩

def effectOn (batch a extra : E) : E :=
  let immune := E.has batch.first.second.second.first a
  let guards := E.bin .count batch.first.second.second.second.first a
  let direct := E.call countByTarget.key (.pair batch.second (.un .just a))
  .call mitigate.key (.pair immune (.pair guards (.bin .add direct extra)))

def replacementDamage : Formula :=
  let x := E.var "受护者"
  let direct := effectOn (.first (.var "重定向")) x (.n 0)
  ⟨"G3.替死余量","重定向",.pair incomingTy cardSet,.nat,
    .fold "受护者" "转入" (.un (.cast .seq) (.second (.var "重定向"))) (.n 0)
      (.bin .add (.var "转入") direct.second)⟩

def danger : Formula :=
  let input := E.var "判断"
  ⟨"G3.主死","判断",.pair .bit .nat,.bit,
    .bin .and (.un .not input.first) (.bin .lt (.n 0) input.second)⟩

/-- G3 联合结果。输出第一项为死亡边集合，第二项为实际耗护袋与主死位。 -/
def resolve : Formula :=
  let batch := E.var "全批"
  let protectedSet := E.var "替死域"
  let a := E.first (.var "卡位")
  let extra := E.cond (.eq a servant) (.var "转入总量") (.n 0)
  let acc := E.var "两项"
  let outcome := E.var "实际"
  let killed := E.bin .and (.un .not (.has protectedSet a))
    (.bin .lt (.n 0) outcome.second)
  let consume := E.un (.cast .bag) (.bin .replicate outcome.first a)
  let rows := E.fold "卡位" "两项" batch.first.first
    (.pair (.empty .set card) (.empty .bag card))
    (.bind "实际" (effectOn batch a extra)
      (.pair (.cond killed (.cat acc.first (.one .set a)) acc.first)
             (.cat acc.second consume)))
  let total := E.call countByTarget.key (.pair batch.second (.lit (.null card)))
  let hero := E.call danger.key (.pair batch.first.second.second.second.second total)
  ⟨"G3.死亡联合","全批",incomingTy,changesTy,
    .bind "替死域" (.call substitutions.key batch.first)
      (.bind "转入总量" (.call replacementDamage.key (.pair batch protectedSet))
        (.bind "结果" rows
          (.pair (.first (.var "结果")) (.pair (.second (.var "结果")) hero))))⟩

/-- 扣耗、死亡和复活同一批，旧尸体与按批前尸体域绑定的复活集取差。
    入参为结果、原死亡集、复活集、旧护卫、LL 位、旧死亡标志和旧主死位。 -/
def previousTy := Ty.pair cardSet (.pair cardSet (.pair guardTy (.pair .bit (.pair cardSet .bit))))
def afterTy := Ty.pair cardSet (.pair guardTy (.pair cardSet .bit))
def applyChanges : Formula :=
  let x := E.var "写盘"
  let change := x.first
  let old := x.second
  let revived := old.second.first
  let guards := old.second.second.first
  let marks := old.second.second.second.second.first
  let ll := old.second.second.second.first
  let demand := old.second.second.second.second.second
  let a := E.var "旧尸体"
  let remain := E.fold "旧尸体" "保留" (.un (.cast .seq) old.first) (.empty .set card)
    (.cond (.has revived a) (.var "保留") (.cat (.var "保留") (.one .set a)))
  let g := E.var "护"
  let count := E.bin .count guards g
  let debit := E.bin .count change.second.first g
  let left := E.fold "护" "所余" (.un (.cast .seq) (.un (.cast .set) guards)) (.empty .bag card)
    (.cat (.var "所余") (.un (.cast .bag) (.bin .replicate (.bin .sub count debit) g)))
  ⟨"G3.生死提交","写盘",.pair changesTy previousTy,afterTy,
    .pair (.cat remain change.first) (.pair left
      (.pair (.cond ll (.cat marks change.first) marks) (.bin .or demand change.second.second)))⟩

def batchLibrary : Library :=
  [applyChanges, resolve, substitutions, replacementDamage, countByTarget, mitigate, danger]

end Rule.Death
