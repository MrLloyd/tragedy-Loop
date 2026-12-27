import Rules.CastingLayout

/-! 由 audit/algebra/casting_constants.py 展开，只有常量值。行号、ID 和字段见同目录 casting-index.tsv。 -/
namespace Rule.Constants
open Casting
set_option maxRecDepth 4096

def characterT := Ty.pair cardT (.pair (seqT areaT) (.pair (seqT areaT)
  (.pair (seqT (.key "属性")) (.pair (.opt .nat) (seqT (.pair .nat .bit))))))
def ruleRowT := Ty.pair scopeT (.pair ruleT (.pair .bit (.pair textT (seqT (.pair faceT .nat)))))
def identityT := Ty.pair scopeT (.pair (.key "身份号") (.pair roleT (.pair (.opt .nat) (seqT (.key "特性")))))
def incidentT := Ty.pair scopeT (.pair eventT textT)
def actionT := Ty.pair (.key "阵营") (.pair (.key "牌") (.pair .nat (.pair .bit (.key "牌组"))))
def actionsT := seqT actionT
def actorCardT := Ty.pair actorT cardT
def actorAreaT := Ty.pair actorT areaT

def boards : V := .many .seq (.key "区域") [.key "区域" "医院", .key "区域" "神社", .key "区域" "都市", .key "区域" "学校"]
def modules : V := .many .seq (.key "模组") [.key "模组" "FS", .key "模组" "BTX", .key "模组" "BTX+", .key "模组" "MZ", .key "模组" "MC", .key "模组" "HSA", .key "模组" "WM", .key "模组" "AHR", .key "模组" "LL"]
def seats : V := .many .seq (.key "席") [.key "席" "J", .key "席" "0", .key "席" "1", .key "席" "2"]
def actorCards : V := .many .seq (actorCardT) [.pair (.key "当事人" "女学生") (.key "卡" "女学生"), .pair (.key "当事人" "教主") (.key "卡" "教主"), .pair (.key "当事人" "局外人") (.key "卡" "局外人"), .pair (.key "当事人" "小女孩") (.key "卡" "小女孩"), .pair (.key "当事人" "大人物") (.key "卡" "大人物"), .pair (.key "当事人" "住院患者") (.key "卡" "住院患者"), .pair (.key "当事人" "转校生") (.key "卡" "转校生"), .pair (.key "当事人" "妹妹") (.key "卡" "妹妹"), .pair (.key "当事人" "护士") (.key "卡" "护士"), .pair (.key "当事人" "御神木") (.key "卡" "御神木"), .pair (.key "当事人" "情报商") (.key "卡" "情报商"), .pair (.key "当事人" "临时工？") (.key "卡" "临时工？"), .pair (.key "当事人" "AI") (.key "卡" "AI"), .pair (.key "当事人" "UP主") (.key "卡" "UP主"), .pair (.key "当事人" "偶像") (.key "卡" "偶像"), .pair (.key "当事人" "鉴别员") (.key "卡" "鉴别员"), .pair (.key "当事人" "临时工") (.key "卡" "临时工"), .pair (.key "当事人" "媒体人") (.key "卡" "媒体人"), .pair (.key "当事人" "仙人") (.key "卡" "仙人"), .pair (.key "当事人" "军人") (.key "卡" "军人"), .pair (.key "当事人" "医生") (.key "卡" "医生"), .pair (.key "当事人" "刑警") (.key "卡" "刑警"), .pair (.key "当事人" "巫女") (.key "卡" "巫女"), .pair (.key "当事人" "班长") (.key "卡" "班长"), .pair (.key "当事人" "手下") (.key "卡" "手下"), .pair (.key "当事人" "模仿犯") (.key "卡" "模仿犯"), .pair (.key "当事人" "神灵") (.key "卡" "神灵"), .pair (.key "当事人" "幻想") (.key "卡" "幻想"), .pair (.key "当事人" "黑猫") (.key "卡" "黑猫"), .pair (.key "当事人" "上位存在") (.key "卡" "上位存在"), .pair (.key "当事人" "大小姐") (.key "卡" "大小姐"), .pair (.key "当事人" "异界人") (.key "卡" "异界人"), .pair (.key "当事人" "学者") (.key "卡" "学者"), .pair (.key "当事人" "男学生") (.key "卡" "男学生"), .pair (.key "当事人" "职员") (.key "卡" "职员"), .pair (.key "当事人" "教师") (.key "卡" "教师"), .pair (.key "当事人" "从者") (.key "卡" "从者")]
def actorAreas : V := .many .seq (actorAreaT) [.pair (.key "当事人" "医院") (.key "区域" "医院"), .pair (.key "当事人" "神社") (.key "区域" "神社"), .pair (.key "当事人" "都市") (.key "区域" "都市"), .pair (.key "当事人" "学校") (.key "区域" "学校")]

def characters : V := .many .seq characterT [
  .pair (.key "卡" "女学生") (.pair (.many .seq (.key "区域") [.key "区域" "学校"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "学生", .key "属性" "少女"]) (.pair (.just (.n 3)) (.many .seq (.pair .nat .bit) [.pair (.n 2) (.b false)]))))), -- K.女学生
  .pair (.key "卡" "教主") (.pair (.many .seq (.key "区域") [.key "区域" "神社"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "成人", .key "属性" "女性"]) (.pair (.just (.n 3)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b false), .pair (.n 4) (.b true)]))))), -- K.教主
  .pair (.key "卡" "局外人") (.pair (.many .seq (.key "区域") [.key "区域" "学校"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "学生", .key "属性" "少年"]) (.pair (.just (.n 3)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b false)]))))), -- K.局外人
  .pair (.key "卡" "小女孩") (.pair (.many .seq (.key "区域") [.key "区域" "学校"]) (.pair (.many .seq (.key "区域") [.key "区域" "神社", .key "区域" "都市", .key "区域" "医院"]) (.pair (.many .seq (.key "属性") [.key "属性" "学生", .key "属性" "少女"]) (.pair (.just (.n 1)) (.many .seq (.pair .nat .bit) [.pair (.n 1) (.b false), .pair (.n 3) (.b true)]))))), -- K.小女孩
  .pair (.key "卡" "大人物") (.pair (.many .seq (.key "区域") [.key "区域" "都市"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "成人", .key "属性" "男性"]) (.pair (.just (.n 4)) (.many .seq (.pair .nat .bit) [.pair (.n 5) (.b true)]))))), -- K.大人物
  .pair (.key "卡" "住院患者") (.pair (.many .seq (.key "区域") [.key "区域" "医院"]) (.pair (.many .seq (.key "区域") [.key "区域" "学校", .key "区域" "都市", .key "区域" "神社"]) (.pair (.many .seq (.key "属性") [.key "属性" "少年"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) []))))), -- K.住院患者
  .pair (.key "卡" "转校生") (.pair (.many .seq (.key "区域") [.key "区域" "学校"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "学生", .key "属性" "少女"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 2) (.b false)]))))), -- K.转校生
  .pair (.key "卡" "妹妹") (.pair (.many .seq (.key "区域") [.key "区域" "神社"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "少女", .key "属性" "妹妹"]) (.pair (.just (.n 3)) (.many .seq (.pair .nat .bit) [.pair (.n 5) (.b false)]))))), -- K.妹妹
  .pair (.key "卡" "护士") (.pair (.many .seq (.key "区域") [.key "区域" "医院"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "成人", .key "属性" "女性"]) (.pair (.just (.n 3)) (.many .seq (.pair .nat .bit) [.pair (.n 2) (.b false)]))))), -- K.护士
  .pair (.key "卡" "御神木") (.pair (.many .seq (.key "区域") [.key "区域" "神社"]) (.pair (.many .seq (.key "区域") [.key "区域" "学校", .key "区域" "都市", .key "区域" "医院"]) (.pair (.many .seq (.key "属性") [.key "属性" "植物"]) (.pair (.just (.n 4)) (.many .seq (.pair .nat .bit) []))))), -- K.御神木
  .pair (.key "卡" "情报商") (.pair (.many .seq (.key "区域") [.key "区域" "都市"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "女性", .key "属性" "成人"]) (.pair (.just (.n 3)) (.many .seq (.pair .nat .bit) [.pair (.n 5) (.b true)]))))), -- K.情报商
  .pair (.key "卡" "临时工？") (.pair (.many .seq (.key "区域") [.key "区域" "都市"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "少女"]) (.pair (.just (.n 3)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b true)]))))), -- K.临时工？
  .pair (.key "卡" "AI") (.pair (.many .seq (.key "区域") [.key "区域" "都市"]) (.pair (.many .seq (.key "区域") [.key "区域" "神社", .key "区域" "医院", .key "区域" "学校"]) (.pair (.many .seq (.key "属性") [.key "属性" "造物"]) (.pair (.just (.n 4)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b true)]))))), -- K.AI
  .pair (.key "卡" "UP主") (.pair (.many .seq (.key "区域") [.key "区域" "远方"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "男性", .key "属性" "学生"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b false)]))))), -- K.UP主
  .pair (.key "卡" "偶像") (.pair (.many .seq (.key "区域") [.key "区域" "都市"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "学生", .key "属性" "少女"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b false), .pair (.n 4) (.b false)]))))), -- K.偶像
  .pair (.key "卡" "鉴别员") (.pair (.many .seq (.key "区域") [.key "区域" "都市"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "成人", .key "属性" "男性"]) (.pair (.just (.n 3)) (.many .seq (.pair .nat .bit) [.pair (.n 2) (.b true), .pair (.n 5) (.b true)]))))), -- K.鉴别员
  .pair (.key "卡" "临时工") (.pair (.many .seq (.key "区域") [.key "区域" "都市"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "成人", .key "属性" "男性"]) (.pair (.just (.n 1)) (.many .seq (.pair .nat .bit) []))))), -- K.临时工
  .pair (.key "卡" "媒体人") (.pair (.many .seq (.key "区域") [.key "区域" "都市"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "成人", .key "属性" "男性"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 2) (.b false), .pair (.n 2) (.b false)]))))), -- K.媒体人
  .pair (.key "卡" "仙人") (.pair (.many .seq (.key "区域") [.key "区域" "神社", .key "区域" "医院"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "成人", .key "属性" "男性"]) (.pair (.null .nat) (.many .seq (.pair .nat .bit) [.pair (.n 5) (.b true)]))))), -- K.仙人
  .pair (.key "卡" "军人") (.pair (.many .seq (.key "区域") [.key "区域" "医院"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "男性", .key "属性" "成人"]) (.pair (.just (.n 3)) (.many .seq (.pair .nat .bit) [.pair (.n 2) (.b true), .pair (.n 5) (.b true)]))))), -- K.军人
  .pair (.key "卡" "医生") (.pair (.many .seq (.key "区域") [.key "区域" "医院"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "成人", .key "属性" "男性"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 2) (.b false), .pair (.n 3) (.b false)]))))), -- K.医生
  .pair (.key "卡" "刑警") (.pair (.many .seq (.key "区域") [.key "区域" "都市"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "男性", .key "属性" "成人"]) (.pair (.just (.n 3)) (.many .seq (.pair .nat .bit) [.pair (.n 4) (.b true), .pair (.n 5) (.b true)]))))), -- K.刑警
  .pair (.key "卡" "巫女") (.pair (.many .seq (.key "区域") [.key "区域" "神社"]) (.pair (.many .seq (.key "区域") [.key "区域" "都市"]) (.pair (.many .seq (.key "属性") [.key "属性" "学生", .key "属性" "少女"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b false), .pair (.n 5) (.b true)]))))), -- K.巫女
  .pair (.key "卡" "班长") (.pair (.many .seq (.key "区域") [.key "区域" "学校"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "学生", .key "属性" "少女"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 2) (.b false)]))))), -- K.班长
  .pair (.key "卡" "手下") (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "成人", .key "属性" "男性"]) (.pair (.just (.n 1)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b false)]))))), -- K.手下
  .pair (.key "卡" "模仿犯") (.pair (.many .seq (.key "区域") [.key "区域" "都市"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "学生", .key "属性" "少年"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b false)]))))), -- K.模仿犯
  .pair (.key "卡" "神灵") (.pair (.many .seq (.key "区域") [.key "区域" "神社"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "男性", .key "属性" "女性"]) (.pair (.just (.n 3)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b true), .pair (.n 5) (.b false)]))))), -- K.神灵
  .pair (.key "卡" "幻想") (.pair (.many .seq (.key "区域") [.key "区域" "神社"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "虚构", .key "属性" "女性"]) (.pair (.just (.n 3)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b true), .pair (.n 4) (.b false)]))))), -- K.幻想
  .pair (.key "卡" "黑猫") (.pair (.many .seq (.key "区域") [.key "区域" "神社"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "动物"]) (.pair (.just (.n 0)) (.many .seq (.pair .nat .bit) []))))), -- K.黑猫
  .pair (.key "卡" "上位存在") (.pair (.many .seq (.key "区域") [.key "区域" "神社"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "少女"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b true)]))))), -- K.上位存在
  .pair (.key "卡" "大小姐") (.pair (.many .seq (.key "区域") [.key "区域" "学校"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "学生", .key "属性" "少女"]) (.pair (.just (.n 1)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b false)]))))), -- K.大小姐
  .pair (.key "卡" "异界人") (.pair (.many .seq (.key "区域") [.key "区域" "神社"]) (.pair (.many .seq (.key "区域") [.key "区域" "医院"]) (.pair (.many .seq (.key "属性") [.key "属性" "学生", .key "属性" "少女"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 4) (.b true), .pair (.n 5) (.b true)]))))), -- K.异界人
  .pair (.key "卡" "学者") (.pair (.many .seq (.key "区域") [.key "区域" "医院"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "男性", .key "属性" "成人"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b false)]))))), -- K.学者
  .pair (.key "卡" "男学生") (.pair (.many .seq (.key "区域") [.key "区域" "学校"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "学生", .key "属性" "少年"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 2) (.b false)]))))), -- K.男学生
  .pair (.key "卡" "职员") (.pair (.many .seq (.key "区域") [.key "区域" "都市"]) (.pair (.many .seq (.key "区域") [.key "区域" "学校"]) (.pair (.many .seq (.key "属性") [.key "属性" "男性", .key "属性" "成人"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b false)]))))), -- K.职员
  .pair (.key "卡" "教师") (.pair (.many .seq (.key "区域") [.key "区域" "学校"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "女性", .key "属性" "成人"]) (.pair (.just (.n 2)) (.many .seq (.pair .nat .bit) [.pair (.n 3) (.b false), .pair (.n 4) (.b true)]))))), -- K.教师
  .pair (.key "卡" "从者") (.pair (.many .seq (.key "区域") [.key "区域" "学校", .key "区域" "都市"]) (.pair (.many .seq (.key "区域") []) (.pair (.many .seq (.key "属性") [.key "属性" "成人", .key "属性" "女性"]) (.pair (.just (.n 3)) (.many .seq (.pair .nat .bit) [.pair (.n 4) (.b true)])))))] -- K.从者

def rules : V := .many .seq ruleRowT [
  .pair (.key "模组" "FS") (.pair (.key "规则" "FS.R1") (.pair (.b true) (.pair (.key "文本" "复仇的火种") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1)])))), -- FS.R1
  .pair (.key "模组" "FS") (.pair (.key "规则" "FS.R2") (.pair (.b true) (.pair (.key "文本" "守护此地") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "邪教徒") (.null roleT)) (.n 1)])))), -- FS.R2
  .pair (.key "模组" "FS") (.pair (.key "规则" "FS.R3") (.pair (.b true) (.pair (.key "文本" "谋杀计划") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "杀手") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1)])))), -- FS.R3
  .pair (.key "模组" "FS") (.pair (.key "规则" "FS.R4") (.pair (.b false) (.pair (.key "文本" "开膛者的魔影") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1)])))), -- FS.R4
  .pair (.key "模组" "FS") (.pair (.key "规则" "FS.R5") (.pair (.b false) (.pair (.key "文本" "最黑暗的剧本") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "暴徒") (.null roleT)) (.n 2), .pair (.pair (.key "身份" "亲友") (.null roleT)) (.n 1)])))), -- FS.R5
  .pair (.key "模组" "FS") (.pair (.key "规则" "FS.R6") (.pair (.b false) (.pair (.key "文本" "流言四起") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- FS.R6
  .pair (.key "模组" "BTX") (.pair (.key "规则" "BTX.R1") (.pair (.b true) (.pair (.key "文本" "和我签订契约吧！") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1)])))), -- BTX.R1
  .pair (.key "模组" "BTX") (.pair (.key "规则" "BTX.R2") (.pair (.b true) (.pair (.key "文本" "巨大定时炸弹X") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "魔女") (.null roleT)) (.n 1)])))), -- BTX.R2
  .pair (.key "模组" "BTX") (.pair (.key "规则" "BTX.R3") (.pair (.b true) (.pair (.key "文本" "改变未来") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "邪教徒") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "时间旅者") (.null roleT)) (.n 1)])))), -- BTX.R3
  .pair (.key "模组" "BTX") (.pair (.key "规则" "BTX.R4") (.pair (.b true) (.pair (.key "文本" "被封印的邪灵") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "邪教徒") (.null roleT)) (.n 1)])))), -- BTX.R4
  .pair (.key "模组" "BTX") (.pair (.key "规则" "BTX.R5") (.pair (.b true) (.pair (.key "文本" "谋杀计划") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "杀手") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1)])))), -- BTX.R5
  .pair (.key "模组" "BTX") (.pair (.key "规则" "BTX.R6") (.pair (.b false) (.pair (.key "文本" "因果线") (.many .seq (.pair faceT .nat) [])))), -- BTX.R6
  .pair (.key "模组" "BTX") (.pair (.key "规则" "BTX.R7") (.pair (.b false) (.pair (.key "文本" "好友圈") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "亲友") (.null roleT)) (.n 2), .pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- BTX.R7
  .pair (.key "模组" "BTX") (.pair (.key "规则" "BTX.R8") (.pair (.b false) (.pair (.key "文本" "妄想扩大病毒") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- BTX.R8
  .pair (.key "模组" "BTX") (.pair (.key "规则" "BTX.R9") (.pair (.b false) (.pair (.key "文本" "恋爱风景线") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "心上人") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "求爱者") (.null roleT)) (.n 1)])))), -- BTX.R9
  .pair (.key "模组" "BTX") (.pair (.key "规则" "BTX.R10") (.pair (.b false) (.pair (.key "文本" "未知因子Χ") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "不安定因子") (.null roleT)) (.n 1)])))), -- BTX.R10
  .pair (.key "模组" "BTX") (.pair (.key "规则" "BTX.R11") (.pair (.b false) (.pair (.key "文本" "流言四起") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- BTX.R11
  .pair (.key "模组" "BTX") (.pair (.key "规则" "BTX.R12") (.pair (.b false) (.pair (.key "文本" "潜伏的杀人狂") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "亲友") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1)])))), -- BTX.R12
  .pair (.key "模组" "BTX+") (.pair (.key "规则" "BTX+.R1") (.pair (.b true) (.pair (.key "文本" "和我签订契约吧！") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1)])))), -- BTX+.R1
  .pair (.key "模组" "BTX+") (.pair (.key "规则" "BTX+.R2") (.pair (.b true) (.pair (.key "文本" "巨大定时炸弹X") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "魔女") (.null roleT)) (.n 1)])))), -- BTX+.R2
  .pair (.key "模组" "BTX+") (.pair (.key "规则" "BTX+.R3") (.pair (.b true) (.pair (.key "文本" "改变未来") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "邪教徒") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "时间旅者") (.null roleT)) (.n 1)])))), -- BTX+.R3
  .pair (.key "模组" "BTX+") (.pair (.key "规则" "BTX+.R4") (.pair (.b true) (.pair (.key "文本" "被封印的邪灵") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "邪教徒") (.null roleT)) (.n 1)])))), -- BTX+.R4
  .pair (.key "模组" "BTX+") (.pair (.key "规则" "BTX+.R5") (.pair (.b true) (.pair (.key "文本" "谋杀计划") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "杀手") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1)])))), -- BTX+.R5
  .pair (.key "模组" "BTX+") (.pair (.key "规则" "BTX+.R6") (.pair (.b false) (.pair (.key "文本" "因果线") (.many .seq (.pair faceT .nat) [])))), -- BTX+.R6
  .pair (.key "模组" "BTX+") (.pair (.key "规则" "BTX+.R7") (.pair (.b false) (.pair (.key "文本" "好友圈") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "亲友") (.null roleT)) (.n 2), .pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- BTX+.R7
  .pair (.key "模组" "BTX+") (.pair (.key "规则" "BTX+.R8") (.pair (.b false) (.pair (.key "文本" "妄想扩大病毒") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- BTX+.R8
  .pair (.key "模组" "BTX+") (.pair (.key "规则" "BTX+.R9") (.pair (.b false) (.pair (.key "文本" "恋爱风景线") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "心上人") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "求爱者") (.null roleT)) (.n 1)])))), -- BTX+.R9
  .pair (.key "模组" "BTX+") (.pair (.key "规则" "BTX+.R10") (.pair (.b false) (.pair (.key "文本" "未知因子Χ") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "不安定因子") (.null roleT)) (.n 1)])))), -- BTX+.R10
  .pair (.key "模组" "BTX+") (.pair (.key "规则" "BTX+.R11") (.pair (.b false) (.pair (.key "文本" "流言四起") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- BTX+.R11
  .pair (.key "模组" "BTX+") (.pair (.key "规则" "BTX+.R12") (.pair (.b false) (.pair (.key "文本" "潜伏的杀人狂") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "亲友") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1)])))), -- BTX+.R12
  .pair (.key "模组" "BTX+") (.pair (.key "规则" "BTX+.R13") (.pair (.b false) (.pair (.key "文本" "超越世界线") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- BTX+.R13
  .pair (.key "模组" "MZ") (.pair (.key "规则" "MZ.R1") (.pair (.b true) (.pair (.key "文本" "因果之绊") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "亲友") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- MZ.R1
  .pair (.key "模组" "MZ") (.pair (.key "规则" "MZ.R2") (.pair (.b true) (.pair (.key "文本" "男子汉的战争") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "忍者") (.null roleT)) (.n 1)])))), -- MZ.R2
  .pair (.key "模组" "MZ") (.pair (.key "规则" "MZ.R3") (.pair (.b true) (.pair (.key "文本" "绝密报告") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- MZ.R3
  .pair (.key "模组" "MZ") (.pair (.key "规则" "MZ.R4") (.pair (.b true) (.pair (.key "文本" "被封印的邪灵") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "邪教徒") (.null roleT)) (.n 1)])))), -- MZ.R4
  .pair (.key "模组" "MZ") (.pair (.key "规则" "MZ.R5") (.pair (.b true) (.pair (.key "文本" "魔爪渐进") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "邪教徒") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "忍者") (.null roleT)) (.n 1)])))), -- MZ.R5
  .pair (.key "模组" "MZ") (.pair (.key "规则" "MZ.R6") (.pair (.b false) (.pair (.key "文本" "X异因子") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "不安定因子") (.null roleT)) (.n 1)])))), -- MZ.R6
  .pair (.key "模组" "MZ") (.pair (.key "规则" "MZ.R7") (.pair (.b false) (.pair (.key "文本" "心无灵犀") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "魔术师") (.null roleT)) (.n 1)])))), -- MZ.R7
  .pair (.key "模组" "MZ") (.pair (.key "规则" "MZ.R8") (.pair (.b false) (.pair (.key "文本" "死亡真人秀") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "魔术师") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "永生者") (.null roleT)) (.n 1)])))), -- MZ.R8
  .pair (.key "模组" "MZ") (.pair (.key "规则" "MZ.R9") (.pair (.b false) (.pair (.key "文本" "灭亡讴歌") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "预言家") (.null roleT)) (.n 1)])))), -- MZ.R9
  .pair (.key "模组" "MZ") (.pair (.key "规则" "MZ.R10") (.pair (.b false) (.pair (.key "文本" "爱与恨的螺旋") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "亲友") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "强迫症") (.null roleT)) (.n 1)])))), -- MZ.R10
  .pair (.key "模组" "MZ") (.pair (.key "规则" "MZ.R11") (.pair (.b false) (.pair (.key "文本" "诸神之骰") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "强迫症") (.null roleT)) (.n 1)])))), -- MZ.R11
  .pair (.key "模组" "MZ") (.pair (.key "规则" "MZ.R12") (.pair (.b false) (.pair (.key "文本" "魔女的茶会") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "亲友") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "魔女") (.null roleT)) (.n 2)])))), -- MZ.R12
  .pair (.key "模组" "MC") (.pair (.key "规则" "MC.R1") (.pair (.b true) (.pair (.key "文本" "事件交织的罗网") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "愚者") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- MC.R1
  .pair (.key "模组" "MC") (.pair (.key "规则" "MC.R2") (.pair (.b true) (.pair (.key "文本" "命悬一线的计划") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "杀手") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1)])))), -- MC.R2
  .pair (.key "模组" "MC") (.pair (.key "规则" "MC.R3") (.pair (.b true) (.pair (.key "文本" "士的宁毒液") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "投毒者") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "愚者") (.null roleT)) (.n 1)])))), -- MC.R3
  .pair (.key "模组" "MC") (.pair (.key "规则" "MC.R4") (.pair (.b true) (.pair (.key "文本" "谋杀计划") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "杀手") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1)])))), -- MC.R4
  .pair (.key "模组" "MC") (.pair (.key "规则" "MC.R5") (.pair (.b true) (.pair (.key "文本" "黑暗学园") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1)])))), -- MC.R5
  .pair (.key "模组" "MC") (.pair (.key "规则" "MC.R6") (.pair (.b false) (.pair (.key "文本" "双子的诡计") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "偏执狂") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "双胞胎") (.null roleT)) (.n 1)])))), -- MC.R6
  .pair (.key "模组" "MC") (.pair (.key "规则" "MC.R7") (.pair (.b false) (.pair (.key "文本" "愚者之舞") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "愚者") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "亲友") (.null roleT)) (.n 1)])))), -- MC.R7
  .pair (.key "模组" "MC") (.pair (.key "规则" "MC.R8") (.pair (.b false) (.pair (.key "文本" "我是名侦探") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "亲友") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "侦探") (.null roleT)) (.n 1)])))), -- MC.R8
  .pair (.key "模组" "MC") (.pair (.key "规则" "MC.R9") (.pair (.b false) (.pair (.key "文本" "潜伏的杀人狂") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "亲友") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1)])))), -- MC.R9
  .pair (.key "模组" "MC") (.pair (.key "规则" "MC.R10") (.pair (.b false) (.pair (.key "文本" "火药的味道") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1)])))), -- MC.R10
  .pair (.key "模组" "MC") (.pair (.key "规则" "MC.R11") (.pair (.b false) (.pair (.key "文本" "绝对意志") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "强迫症") (.null roleT)) (.n 1)])))), -- MC.R11
  .pair (.key "模组" "MC") (.pair (.key "规则" "MC.R12") (.pair (.b false) (.pair (.key "文本" "隔离病房惊魂记") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "偏执狂") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "心理医生") (.null roleT)) (.n 1)])))), -- MC.R12
  .pair (.key "模组" "HSA") (.pair (.key "规则" "HSA.R1") (.pair (.b true) (.pair (.key "文本" "古墓活尸") (.many .seq (.pair faceT .nat) [])))), -- HSA.R1
  .pair (.key "模组" "HSA") (.pair (.key "规则" "HSA.R2") (.pair (.b true) (.pair (.key "文本" "月夜凶兽") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "狼人") (.null roleT)) (.n 1)])))), -- HSA.R2
  .pair (.key "模组" "HSA") (.pair (.key "规则" "HSA.R3") (.pair (.b true) (.pair (.key "文本" "被诅咒的土地") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "鬼魂") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "纸老虎") (.null roleT)) (.n 1)])))), -- HSA.R3
  .pair (.key "模组" "HSA") (.pair (.key "规则" "HSA.R4") (.pair (.b true) (.pair (.key "文本" "雾中夜惊梦") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "梦魇") (.null roleT)) (.n 1)])))), -- HSA.R4
  .pair (.key "模组" "HSA") (.pair (.key "规则" "HSA.R5") (.pair (.b true) (.pair (.key "文本" "高贵的血族") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "吸血鬼") (.null roleT)) (.n 1)])))), -- HSA.R5
  .pair (.key "模组" "HSA") (.pair (.key "规则" "HSA.R6") (.pair (.b false) (.pair (.key "文本" "不听劝的人") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "纸老虎") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "胆小鬼") (.null roleT)) (.n 1)])))), -- HSA.R6
  .pair (.key "模组" "HSA") (.pair (.key "规则" "HSA.R7") (.pair (.b false) (.pair (.key "文本" "少女大危机") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1)])))), -- HSA.R7
  .pair (.key "模组" "HSA") (.pair (.key "规则" "HSA.R8") (.pair (.b false) (.pair (.key "文本" "心慌派对") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "鬼魂") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "求爱者") (.null roleT)) (.n 1)])))), -- HSA.R8
  .pair (.key "模组" "HSA") (.pair (.key "规则" "HSA.R9") (.pair (.b false) (.pair (.key "文本" "怪物们的阴谋") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- HSA.R9
  .pair (.key "模组" "HSA") (.pair (.key "规则" "HSA.R10") (.pair (.b false) (.pair (.key "文本" "恋爱风景线") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "求爱者") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "心上人") (.null roleT)) (.n 1)])))), -- HSA.R10
  .pair (.key "模组" "HSA") (.pair (.key "规则" "HSA.R11") (.pair (.b false) (.pair (.key "文本" "恐慌与妄想") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "胆小鬼") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "魔女") (.null roleT)) (.n 1)])))), -- HSA.R11
  .pair (.key "模组" "HSA") (.pair (.key "规则" "HSA.R12") (.pair (.b false) (.pair (.key "文本" "魔女遗咒") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "魔女") (.null roleT)) (.n 1)])))), -- HSA.R12
  .pair (.key "模组" "WM") (.pair (.key "规则" "WM.R1") (.pair (.b true) (.pair (.key "文本" "外神合唱曲") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "祭品") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "永生者") (.null roleT)) (.n 1)])))), -- WM.R1
  .pair (.key "模组" "WM") (.pair (.key "规则" "WM.R2") (.pair (.b true) (.pair (.key "文本" "巨大定时炸弹Y") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "魔女") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "深潜者") (.null roleT)) (.n 1)])))), -- WM.R2
  .pair (.key "模组" "WM") (.pair (.key "规则" "WM.R3") (.pair (.b true) (.pair (.key "文本" "染血的仪式") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "魔女") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "永生者") (.null roleT)) (.n 1)])))), -- WM.R3
  .pair (.key "模组" "WM") (.pair (.key "规则" "WM.R4") (.pair (.b true) (.pair (.key "文本" "达贡的福音书") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "邪教徒") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "深潜者") (.null roleT)) (.n 1)])))), -- WM.R4
  .pair (.key "模组" "WM") (.pair (.key "规则" "WM.R5") (.pair (.b true) (.pair (.key "文本" "黄衣之王") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "祭品") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "邪教徒") (.null roleT)) (.n 1)])))), -- WM.R5
  .pair (.key "模组" "WM") (.pair (.key "规则" "WM.R6") (.pair (.b false) (.pair (.key "文本" "伊斯之伟大种族") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "时间旅者") (.null roleT)) (.n 1)])))), -- WM.R6
  .pair (.key "模组" "WM") (.pair (.key "规则" "WM.R7") (.pair (.b false) (.pair (.key "文本" "抗争者") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "巫师") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1)])))), -- WM.R7
  .pair (.key "模组" "WM") (.pair (.key "规则" "WM.R8") (.pair (.b false) (.pair (.key "文本" "无貌之神") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "巫师") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "无面者") (.null roleT)) (.n 1)])))), -- WM.R8
  .pair (.key "模组" "WM") (.pair (.key "规则" "WM.R9") (.pair (.b false) (.pair (.key "文本" "流言四起") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- WM.R9
  .pair (.key "模组" "WM") (.pair (.key "规则" "WM.R10") (.pair (.b false) (.pair (.key "文本" "深渊之都的私语") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "深潜者") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "偏执狂") (.null roleT)) (.n 1)])))), -- WM.R10
  .pair (.key "模组" "WM") (.pair (.key "规则" "WM.R11") (.pair (.b false) (.pair (.key "文本" "疯狂的真相") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "偏执狂") (.null roleT)) (.n 1)])))), -- WM.R11
  .pair (.key "模组" "WM") (.pair (.key "规则" "WM.R12") (.pair (.b false) (.pair (.key "文本" "见证恐惧") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "目击者") (.null roleT)) (.n 1)])))), -- WM.R12
  .pair (.key "模组" "AHR") (.pair (.key "规则" "AHR.R1") (.pair (.b true) (.pair (.key "文本" "次元融合计划") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "叙述者") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "次元旅者") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "因果残片") (.null roleT)) (.n 1)])))), -- AHR.R1
  .pair (.key "模组" "AHR") (.pair (.key "规则" "AHR.R2") (.pair (.b true) (.pair (.key "文本" "童话里的杀人鬼") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "童谣") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1)])))), -- AHR.R2
  .pair (.key "模组" "AHR") (.pair (.key "规则" "AHR.R3") (.pair (.b true) (.pair (.key "文本" "虚幻世界") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "强迫症") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "提线木偶") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1)])))), -- AHR.R3
  .pair (.key "模组" "AHR") (.pair (.key "规则" "AHR.R4") (.pair (.b true) (.pair (.key "文本" "闭锁的未来") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "提线木偶") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "叙述者") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "强迫症") (.just (.key "身份" "关键人物"))) (.n 1)])))), -- AHR.R4
  .pair (.key "模组" "AHR") (.pair (.key "规则" "AHR.R5") (.pair (.b true) (.pair (.key "文本" "鹅妈妈神秘故事") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "提线木偶") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "叙述者") (.null roleT)) (.n 1)])))), -- AHR.R5
  .pair (.key "模组" "AHR") (.pair (.key "规则" "AHR.R6") (.pair (.b false) (.pair (.key "文本" "傀儡之线") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "因果残片") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "布道者") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "平民") (.just (.key "身份" "杀人狂"))) (.n 1)])))), -- AHR.R6
  .pair (.key "模组" "AHR") (.pair (.key "规则" "AHR.R7") (.pair (.b false) (.pair (.key "文本" "化身博士") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "提线木偶") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "关键人物") (.just (.key "身份" "主谋"))) (.n 1)])))), -- AHR.R7
  .pair (.key "模组" "AHR") (.pair (.key "规则" "AHR.R8") (.pair (.b false) (.pair (.key "文本" "恶魔吹着笛子来") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "魔笛手") (.just (.key "身份" "布道者"))) (.n 1)])))), -- AHR.R8
  .pair (.key "模组" "AHR") (.pair (.key "规则" "AHR.R9") (.pair (.b false) (.pair (.key "文本" "爱丽丝梦游仙境") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "爱丽丝") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "传谣人") (.just (.key "身份" "杀人狂"))) (.n 1)])))), -- AHR.R9
  .pair (.key "模组" "AHR") (.pair (.key "规则" "AHR.R10") (.pair (.b false) (.pair (.key "文本" "空想扩大病毒") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "因果残片") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "布道者") (.null roleT)) (.n 1)])))), -- AHR.R10
  .pair (.key "模组" "AHR") (.pair (.key "规则" "AHR.R11") (.pair (.b false) (.pair (.key "文本" "超越世界线") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- AHR.R11
  .pair (.key "模组" "AHR") (.pair (.key "规则" "AHR.R12") (.pair (.b false) (.pair (.key "文本" "难以言喻的怪物") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "布道者") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "传谣人") (.just (.key "身份" "强迫症"))) (.n 1)])))), -- AHR.R12
  .pair (.key "模组" "LL") (.pair (.key "规则" "LL.R1") (.pair (.b true) (.pair (.key "文本" "叛逆的世界") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "因果残片") (.null roleT)) (.n 1)])))), -- LL.R1
  .pair (.key "模组" "LL") (.pair (.key "规则" "LL.R2") (.pair (.b true) (.pair (.key "文本" "封印的终末") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "因果残片") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "不安定因子") (.null roleT)) (.n 1)])))), -- LL.R2
  .pair (.key "模组" "LL") (.pair (.key "规则" "LL.R3") (.pair (.b true) (.pair (.key "文本" "巨大定时炸弹Z") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "魔女") (.null roleT)) (.n 1)])))), -- LL.R3
  .pair (.key "模组" "LL") (.pair (.key "规则" "LL.R4") (.pair (.b true) (.pair (.key "文本" "恶魔的剧本") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "监视者") (.null roleT)) (.n 1)])))), -- LL.R4
  .pair (.key "模组" "LL") (.pair (.key "规则" "LL.R5") (.pair (.b true) (.pair (.key "文本" "最终计划") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "关键人物") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "杀手") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "主谋") (.null roleT)) (.n 1)])))), -- LL.R5
  .pair (.key "模组" "LL") (.pair (.key "规则" "LL.R6") (.pair (.b false) (.pair (.key "文本" "SNS恐慌") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "网络名流") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- LL.R6
  .pair (.key "模组" "LL") (.pair (.key "规则" "LL.R7") (.pair (.b false) (.pair (.key "文本" "X异因子") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "不安定因子") (.null roleT)) (.n 1)])))), -- LL.R7
  .pair (.key "模组" "LL") (.pair (.key "规则" "LL.R8") (.pair (.b false) (.pair (.key "文本" "我才是名侦探") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "监视者") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "密钥") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "怪杰") (.null roleT)) (.n 1)])))), -- LL.R8
  .pair (.key "模组" "LL") (.pair (.key "规则" "LL.R9") (.pair (.b false) (.pair (.key "文本" "捏造的秘密") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)])))), -- LL.R9
  .pair (.key "模组" "LL") (.pair (.key "规则" "LL.R10") (.pair (.b false) (.pair (.key "文本" "真正的怪物") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "杀人狂") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "密钥") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "怪杰") (.null roleT)) (.n 1)])))), -- LL.R10
  .pair (.key "模组" "LL") (.pair (.key "规则" "LL.R11") (.pair (.b false) (.pair (.key "文本" "神话收集者") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "网络名流") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "密钥") (.null roleT)) (.n 1), .pair (.pair (.key "身份" "怪杰") (.null roleT)) (.n 1)])))), -- LL.R11
  .pair (.key "模组" "LL") (.pair (.key "规则" "LL.R12") (.pair (.b false) (.pair (.key "文本" "超越世界线") (.many .seq (.pair faceT .nat) [.pair (.pair (.key "身份" "传谣人") (.null roleT)) (.n 1)]))))] -- LL.R12

def identities : V := .many .seq identityT [
  .pair (.key "模组" "FS") (.pair (.key "身份号" "FS.I1") (.pair (.key "身份" "主谋") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- FS.I1
  .pair (.key "模组" "FS") (.pair (.key "身份号" "FS.I2") (.pair (.key "身份" "亲友") (.pair (.just (.n 2)) (.many .seq (.key "特性") [])))), -- FS.I2
  .pair (.key "模组" "FS") (.pair (.key "身份号" "FS.I3") (.pair (.key "身份" "传谣人") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- FS.I3
  .pair (.key "模组" "FS") (.pair (.key "身份号" "FS.I4") (.pair (.key "身份" "关键人物") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- FS.I4
  .pair (.key "模组" "FS") (.pair (.key "身份号" "FS.I5") (.pair (.key "身份" "暴徒") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- FS.I5
  .pair (.key "模组" "FS") (.pair (.key "身份号" "FS.I6") (.pair (.key "身份" "杀人狂") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- FS.I6
  .pair (.key "模组" "FS") (.pair (.key "身份号" "FS.I7") (.pair (.key "身份" "杀手") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- FS.I7
  .pair (.key "模组" "FS") (.pair (.key "身份号" "FS.I8") (.pair (.key "身份" "邪教徒") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- FS.I8
  .pair (.key "模组" "BTX") (.pair (.key "身份号" "BTX.I1") (.pair (.key "身份" "不安定因子") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- BTX.I1
  .pair (.key "模组" "BTX") (.pair (.key "身份号" "BTX.I2") (.pair (.key "身份" "主谋") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- BTX.I2
  .pair (.key "模组" "BTX") (.pair (.key "身份号" "BTX.I3") (.pair (.key "身份" "亲友") (.pair (.just (.n 2)) (.many .seq (.key "特性") [])))), -- BTX.I3
  .pair (.key "模组" "BTX") (.pair (.key "身份号" "BTX.I4") (.pair (.key "身份" "传谣人") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- BTX.I4
  .pair (.key "模组" "BTX") (.pair (.key "身份号" "BTX.I5") (.pair (.key "身份" "关键人物") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- BTX.I5
  .pair (.key "模组" "BTX") (.pair (.key "身份号" "BTX.I6") (.pair (.key "身份" "心上人") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- BTX.I6
  .pair (.key "模组" "BTX") (.pair (.key "身份号" "BTX.I7") (.pair (.key "身份" "时间旅者") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "不死"])))), -- BTX.I7
  .pair (.key "模组" "BTX") (.pair (.key "身份号" "BTX.I8") (.pair (.key "身份" "杀人狂") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- BTX.I8
  .pair (.key "模组" "BTX") (.pair (.key "身份号" "BTX.I9") (.pair (.key "身份" "杀手") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- BTX.I9
  .pair (.key "模组" "BTX") (.pair (.key "身份号" "BTX.I10") (.pair (.key "身份" "求爱者") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- BTX.I10
  .pair (.key "模组" "BTX") (.pair (.key "身份号" "BTX.I11") (.pair (.key "身份" "邪教徒") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- BTX.I11
  .pair (.key "模组" "BTX") (.pair (.key "身份号" "BTX.I12") (.pair (.key "身份" "魔女") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- BTX.I12
  .pair (.key "模组" "BTX+") (.pair (.key "身份号" "BTX+.I1") (.pair (.key "身份" "不安定因子") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- BTX+.I1
  .pair (.key "模组" "BTX+") (.pair (.key "身份号" "BTX+.I2") (.pair (.key "身份" "主谋") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- BTX+.I2
  .pair (.key "模组" "BTX+") (.pair (.key "身份号" "BTX+.I3") (.pair (.key "身份" "亲友") (.pair (.just (.n 2)) (.many .seq (.key "特性") [])))), -- BTX+.I3
  .pair (.key "模组" "BTX+") (.pair (.key "身份号" "BTX+.I4") (.pair (.key "身份" "传谣人") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- BTX+.I4
  .pair (.key "模组" "BTX+") (.pair (.key "身份号" "BTX+.I5") (.pair (.key "身份" "关键人物") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- BTX+.I5
  .pair (.key "模组" "BTX+") (.pair (.key "身份号" "BTX+.I6") (.pair (.key "身份" "因果残片") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- BTX+.I6
  .pair (.key "模组" "BTX+") (.pair (.key "身份号" "BTX+.I7") (.pair (.key "身份" "心上人") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- BTX+.I7
  .pair (.key "模组" "BTX+") (.pair (.key "身份号" "BTX+.I8") (.pair (.key "身份" "时间旅者") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "不死"])))), -- BTX+.I8
  .pair (.key "模组" "BTX+") (.pair (.key "身份号" "BTX+.I9") (.pair (.key "身份" "杀人狂") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- BTX+.I9
  .pair (.key "模组" "BTX+") (.pair (.key "身份号" "BTX+.I10") (.pair (.key "身份" "杀手") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- BTX+.I10
  .pair (.key "模组" "BTX+") (.pair (.key "身份号" "BTX+.I11") (.pair (.key "身份" "求爱者") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- BTX+.I11
  .pair (.key "模组" "BTX+") (.pair (.key "身份号" "BTX+.I12") (.pair (.key "身份" "邪教徒") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- BTX+.I12
  .pair (.key "模组" "BTX+") (.pair (.key "身份号" "BTX+.I13") (.pair (.key "身份" "魔女") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- BTX+.I13
  .pair (.key "模组" "MZ") (.pair (.key "身份号" "MZ.I1") (.pair (.key "身份" "不安定因子") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- MZ.I1
  .pair (.key "模组" "MZ") (.pair (.key "身份号" "MZ.I2") (.pair (.key "身份" "主谋") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- MZ.I2
  .pair (.key "模组" "MZ") (.pair (.key "身份号" "MZ.I3") (.pair (.key "身份" "亲友") (.pair (.just (.n 2)) (.many .seq (.key "特性") [])))), -- MZ.I3
  .pair (.key "模组" "MZ") (.pair (.key "身份号" "MZ.I4") (.pair (.key "身份" "传谣人") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- MZ.I4
  .pair (.key "模组" "MZ") (.pair (.key "身份号" "MZ.I5") (.pair (.key "身份" "关键人物") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- MZ.I5
  .pair (.key "模组" "MZ") (.pair (.key "身份号" "MZ.I6") (.pair (.key "身份" "强迫症") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- MZ.I6
  .pair (.key "模组" "MZ") (.pair (.key "身份号" "MZ.I7") (.pair (.key "身份" "忍者") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- MZ.I7
  .pair (.key "模组" "MZ") (.pair (.key "身份号" "MZ.I8") (.pair (.key "身份" "杀人狂") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- MZ.I8
  .pair (.key "模组" "MZ") (.pair (.key "身份号" "MZ.I9") (.pair (.key "身份" "永生者") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "不死"])))), -- MZ.I9
  .pair (.key "模组" "MZ") (.pair (.key "身份号" "MZ.I10") (.pair (.key "身份" "邪教徒") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- MZ.I10
  .pair (.key "模组" "MZ") (.pair (.key "身份号" "MZ.I11") (.pair (.key "身份" "预言家") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- MZ.I11
  .pair (.key "模组" "MZ") (.pair (.key "身份号" "MZ.I12") (.pair (.key "身份" "魔女") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- MZ.I12
  .pair (.key "模组" "MZ") (.pair (.key "身份号" "MZ.I13") (.pair (.key "身份" "魔术师") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- MZ.I13
  .pair (.key "模组" "MC") (.pair (.key "身份号" "MC.I1") (.pair (.key "身份" "主谋") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- MC.I1
  .pair (.key "模组" "MC") (.pair (.key "身份号" "MC.I2") (.pair (.key "身份" "亲友") (.pair (.just (.n 2)) (.many .seq (.key "特性") [])))), -- MC.I2
  .pair (.key "模组" "MC") (.pair (.key "身份号" "MC.I3") (.pair (.key "身份" "传谣人") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- MC.I3
  .pair (.key "模组" "MC") (.pair (.key "身份号" "MC.I4") (.pair (.key "身份" "侦探") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "不死"])))), -- MC.I4
  .pair (.key "模组" "MC") (.pair (.key "身份号" "MC.I5") (.pair (.key "身份" "偏执狂") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- MC.I5
  .pair (.key "模组" "MC") (.pair (.key "身份号" "MC.I6") (.pair (.key "身份" "关键人物") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- MC.I6
  .pair (.key "模组" "MC") (.pair (.key "身份号" "MC.I7") (.pair (.key "身份" "双胞胎") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- MC.I7
  .pair (.key "模组" "MC") (.pair (.key "身份号" "MC.I8") (.pair (.key "身份" "强迫症") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- MC.I8
  .pair (.key "模组" "MC") (.pair (.key "身份号" "MC.I9") (.pair (.key "身份" "心理医生") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- MC.I9
  .pair (.key "模组" "MC") (.pair (.key "身份号" "MC.I10") (.pair (.key "身份" "愚者") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- MC.I10
  .pair (.key "模组" "MC") (.pair (.key "身份号" "MC.I11") (.pair (.key "身份" "投毒者") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- MC.I11
  .pair (.key "模组" "MC") (.pair (.key "身份号" "MC.I12") (.pair (.key "身份" "杀人狂") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- MC.I12
  .pair (.key "模组" "MC") (.pair (.key "身份号" "MC.I13") (.pair (.key "身份" "杀手") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- MC.I13
  .pair (.key "模组" "HSA") (.pair (.key "身份号" "HSA.I1") (.pair (.key "身份" "丧尸") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- HSA.I1
  .pair (.key "模组" "HSA") (.pair (.key "身份号" "HSA.I2") (.pair (.key "身份" "传谣人") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- HSA.I2
  .pair (.key "模组" "HSA") (.pair (.key "身份号" "HSA.I3") (.pair (.key "身份" "关键人物") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- HSA.I3
  .pair (.key "模组" "HSA") (.pair (.key "身份号" "HSA.I4") (.pair (.key "身份" "吸血鬼") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好", .key "特性" "不死"])))), -- HSA.I4
  .pair (.key "模组" "HSA") (.pair (.key "身份号" "HSA.I5") (.pair (.key "身份" "心上人") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- HSA.I5
  .pair (.key "模组" "HSA") (.pair (.key "身份号" "HSA.I6") (.pair (.key "身份" "杀人狂") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- HSA.I6
  .pair (.key "模组" "HSA") (.pair (.key "身份号" "HSA.I7") (.pair (.key "身份" "梦魇") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好", .key "特性" "不死"])))), -- HSA.I7
  .pair (.key "模组" "HSA") (.pair (.key "身份号" "HSA.I8") (.pair (.key "身份" "求爱者") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- HSA.I8
  .pair (.key "模组" "HSA") (.pair (.key "身份号" "HSA.I9") (.pair (.key "身份" "狼人") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- HSA.I9
  .pair (.key "模组" "HSA") (.pair (.key "身份号" "HSA.I10") (.pair (.key "身份" "纸老虎") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "不死"])))), -- HSA.I10
  .pair (.key "模组" "HSA") (.pair (.key "身份号" "HSA.I11") (.pair (.key "身份" "胆小鬼") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- HSA.I11
  .pair (.key "模组" "HSA") (.pair (.key "身份号" "HSA.I12") (.pair (.key "身份" "鬼魂") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- HSA.I12
  .pair (.key "模组" "HSA") (.pair (.key "身份号" "HSA.I13") (.pair (.key "身份" "魔女") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- HSA.I13
  .pair (.key "模组" "WM") (.pair (.key "身份号" "WM.I1") (.pair (.key "身份" "传谣人") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- WM.I1
  .pair (.key "模组" "WM") (.pair (.key "身份号" "WM.I2") (.pair (.key "身份" "偏执狂") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- WM.I2
  .pair (.key "模组" "WM") (.pair (.key "身份号" "WM.I3") (.pair (.key "身份" "关键人物") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- WM.I3
  .pair (.key "模组" "WM") (.pair (.key "身份号" "WM.I4") (.pair (.key "身份" "巫师") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- WM.I4
  .pair (.key "模组" "WM") (.pair (.key "身份号" "WM.I5") (.pair (.key "身份" "无面者") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "不死", .key "特性" "无视友好"])))), -- WM.I5
  .pair (.key "模组" "WM") (.pair (.key "身份号" "WM.I6") (.pair (.key "身份" "时间旅者") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "不死"])))), -- WM.I6
  .pair (.key "模组" "WM") (.pair (.key "身份号" "WM.I7") (.pair (.key "身份" "杀人狂") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- WM.I7
  .pair (.key "模组" "WM") (.pair (.key "身份号" "WM.I8") (.pair (.key "身份" "永生者") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "不死"])))), -- WM.I8
  .pair (.key "模组" "WM") (.pair (.key "身份号" "WM.I9") (.pair (.key "身份" "深潜者") (.pair (.just (.n 1)) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- WM.I9
  .pair (.key "模组" "WM") (.pair (.key "身份号" "WM.I10") (.pair (.key "身份" "目击者") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- WM.I10
  .pair (.key "模组" "WM") (.pair (.key "身份号" "WM.I11") (.pair (.key "身份" "祭品") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "不死"])))), -- WM.I11
  .pair (.key "模组" "WM") (.pair (.key "身份号" "WM.I12") (.pair (.key "身份" "邪教徒") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- WM.I12
  .pair (.key "模组" "WM") (.pair (.key "身份号" "WM.I13") (.pair (.key "身份" "魔女") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- WM.I13
  .pair (.key "模组" "AHR") (.pair (.key "身份号" "AHR.I1") (.pair (.key "身份" "主谋") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- AHR.I1
  .pair (.key "模组" "AHR") (.pair (.key "身份号" "AHR.I2") (.pair (.key "身份" "传谣人") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- AHR.I2
  .pair (.key "模组" "AHR") (.pair (.key "身份号" "AHR.I3") (.pair (.key "身份" "关键人物") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- AHR.I3
  .pair (.key "模组" "AHR") (.pair (.key "身份号" "AHR.I4") (.pair (.key "身份" "叙述者") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "不死"])))), -- AHR.I4
  .pair (.key "模组" "AHR") (.pair (.key "身份号" "AHR.I5") (.pair (.key "身份" "因果残片") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- AHR.I5
  .pair (.key "模组" "AHR") (.pair (.key "身份号" "AHR.I6") (.pair (.key "身份" "布道者") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- AHR.I6
  .pair (.key "模组" "AHR") (.pair (.key "身份号" "AHR.I7") (.pair (.key "身份" "强迫症") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"])))), -- AHR.I7
  .pair (.key "模组" "AHR") (.pair (.key "身份号" "AHR.I8") (.pair (.key "身份" "提线木偶") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "傀儡无视友好"])))), -- AHR.I8
  .pair (.key "模组" "AHR") (.pair (.key "身份号" "AHR.I9") (.pair (.key "身份" "杀人狂") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- AHR.I9
  .pair (.key "模组" "AHR") (.pair (.key "身份号" "AHR.I10") (.pair (.key "身份" "次元旅者") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "不死"])))), -- AHR.I10
  .pair (.key "模组" "AHR") (.pair (.key "身份号" "AHR.I11") (.pair (.key "身份" "爱丽丝") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- AHR.I11
  .pair (.key "模组" "AHR") (.pair (.key "身份号" "AHR.I12") (.pair (.key "身份" "童谣") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "傀儡无视友好"])))), -- AHR.I12
  .pair (.key "模组" "AHR") (.pair (.key "身份号" "AHR.I13") (.pair (.key "身份" "魔笛手") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- AHR.I13
  .pair (.key "模组" "LL") (.pair (.key "身份号" "LL.I1") (.pair (.key "身份" "不安定因子") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- LL.I1
  .pair (.key "模组" "LL") (.pair (.key "身份号" "LL.I2") (.pair (.key "身份" "主谋") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- LL.I2
  .pair (.key "模组" "LL") (.pair (.key "身份号" "LL.I3") (.pair (.key "身份" "传谣人") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- LL.I3
  .pair (.key "模组" "LL") (.pair (.key "身份号" "LL.I4") (.pair (.key "身份" "关键人物") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- LL.I4
  .pair (.key "模组" "LL") (.pair (.key "身份号" "LL.I5") (.pair (.key "身份" "因果残片") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- LL.I5
  .pair (.key "模组" "LL") (.pair (.key "身份号" "LL.I6") (.pair (.key "身份" "密钥") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- LL.I6
  .pair (.key "模组" "LL") (.pair (.key "身份号" "LL.I7") (.pair (.key "身份" "怪杰") (.pair (.just (.n 1)) (.many .seq (.key "特性") [.key "特性" "必定无视友好", .key "特性" "不死"])))), -- LL.I7
  .pair (.key "模组" "LL") (.pair (.key "身份号" "LL.I8") (.pair (.key "身份" "杀人狂") (.pair (.just (.n 1)) (.many .seq (.key "特性") [])))), -- LL.I8
  .pair (.key "模组" "LL") (.pair (.key "身份号" "LL.I9") (.pair (.key "身份" "杀手") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "无视友好"])))), -- LL.I9
  .pair (.key "模组" "LL") (.pair (.key "身份号" "LL.I10") (.pair (.key "身份" "监视者") (.pair (.just (.n 1)) (.many .seq (.key "特性") [.key "特性" "不死"])))), -- LL.I10
  .pair (.key "模组" "LL") (.pair (.key "身份号" "LL.I11") (.pair (.key "身份" "网络名流") (.pair (.null .nat) (.many .seq (.key "特性") [])))), -- LL.I11
  .pair (.key "模组" "LL") (.pair (.key "身份号" "LL.I12") (.pair (.key "身份" "魔女") (.pair (.null .nat) (.many .seq (.key "特性") [.key "特性" "必定无视友好"]))))] -- LL.I12

def incidents : V := .many .seq incidentT [
  .pair (.key "模组" "FS") (.pair (.key "事件" "FS.E1") (.key "文本" "不安扩散")), -- FS.E1
  .pair (.key "模组" "FS") (.pair (.key "事件" "FS.E2") (.key "文本" "医院事故")), -- FS.E2
  .pair (.key "模组" "FS") (.pair (.key "事件" "FS.E3") (.key "文本" "失踪")), -- FS.E3
  .pair (.key "模组" "FS") (.pair (.key "事件" "FS.E4") (.key "文本" "散播")), -- FS.E4
  .pair (.key "模组" "FS") (.pair (.key "事件" "FS.E5") (.key "文本" "自杀")), -- FS.E5
  .pair (.key "模组" "FS") (.pair (.key "事件" "FS.E6") (.key "文本" "谋杀")), -- FS.E6
  .pair (.key "模组" "FS") (.pair (.key "事件" "FS.E7") (.key "文本" "远距离杀人")), -- FS.E7
  .pair (.key "模组" "BTX") (.pair (.key "事件" "BTX.E1") (.key "文本" "不安扩散")), -- BTX.E1
  .pair (.key "模组" "BTX") (.pair (.key "事件" "BTX.E2") (.key "文本" "医院事故")), -- BTX.E2
  .pair (.key "模组" "BTX") (.pair (.key "事件" "BTX.E3") (.key "文本" "失踪")), -- BTX.E3
  .pair (.key "模组" "BTX") (.pair (.key "事件" "BTX.E4") (.key "文本" "散播")), -- BTX.E4
  .pair (.key "模组" "BTX") (.pair (.key "事件" "BTX.E5") (.key "文本" "自杀")), -- BTX.E5
  .pair (.key "模组" "BTX") (.pair (.key "事件" "BTX.E6") (.key "文本" "蝴蝶效应")), -- BTX.E6
  .pair (.key "模组" "BTX") (.pair (.key "事件" "BTX.E7") (.key "文本" "谋杀")), -- BTX.E7
  .pair (.key "模组" "BTX") (.pair (.key "事件" "BTX.E8") (.key "文本" "远距离杀人")), -- BTX.E8
  .pair (.key "模组" "BTX") (.pair (.key "事件" "BTX.E9") (.key "文本" "邪气污染")), -- BTX.E9
  .pair (.key "模组" "BTX+") (.pair (.key "事件" "BTX+.E1") (.key "文本" "不安扩散")), -- BTX+.E1
  .pair (.key "模组" "BTX+") (.pair (.key "事件" "BTX+.E2") (.key "文本" "医院事故")), -- BTX+.E2
  .pair (.key "模组" "BTX+") (.pair (.key "事件" "BTX+.E3") (.key "文本" "失踪")), -- BTX+.E3
  .pair (.key "模组" "BTX+") (.pair (.key "事件" "BTX+.E4") (.key "文本" "希望之光")), -- BTX+.E4
  .pair (.key "模组" "BTX+") (.pair (.key "事件" "BTX+.E5") (.key "文本" "散播")), -- BTX+.E5
  .pair (.key "模组" "BTX+") (.pair (.key "事件" "BTX+.E6") (.key "文本" "绝望之暗")), -- BTX+.E6
  .pair (.key "模组" "BTX+") (.pair (.key "事件" "BTX+.E7") (.key "文本" "自杀")), -- BTX+.E7
  .pair (.key "模组" "BTX+") (.pair (.key "事件" "BTX+.E8") (.key "文本" "蝴蝶效应")), -- BTX+.E8
  .pair (.key "模组" "BTX+") (.pair (.key "事件" "BTX+.E9") (.key "文本" "谋杀")), -- BTX+.E9
  .pair (.key "模组" "BTX+") (.pair (.key "事件" "BTX+.E10") (.key "文本" "远距离杀人")), -- BTX+.E10
  .pair (.key "模组" "BTX+") (.pair (.key "事件" "BTX+.E11") (.key "文本" "邪气污染")), -- BTX+.E11
  .pair (.key "模组" "MZ") (.pair (.key "事件" "MZ.E1") (.key "文本" "不安扩散")), -- MZ.E1
  .pair (.key "模组" "MZ") (.pair (.key "事件" "MZ.E2") (.key "文本" "伪装自杀")), -- MZ.E2
  .pair (.key "模组" "MZ") (.pair (.key "事件" "MZ.E3") (.key "文本" "伪造事件")), -- MZ.E3
  .pair (.key "模组" "MZ") (.pair (.key "事件" "MZ.E4") (.key "文本" "医院事故")), -- MZ.E4
  .pair (.key "模组" "MZ") (.pair (.key "事件" "MZ.E5") (.key "文本" "失踪")), -- MZ.E5
  .pair (.key "模组" "MZ") (.pair (.key "事件" "MZ.E6") (.key "文本" "暴乱")), -- MZ.E6
  .pair (.key "模组" "MZ") (.pair (.key "事件" "MZ.E7") (.key "文本" "破局")), -- MZ.E7
  .pair (.key "模组" "MZ") (.pair (.key "事件" "MZ.E8") (.key "文本" "自杀")), -- MZ.E8
  .pair (.key "模组" "MZ") (.pair (.key "事件" "MZ.E9") (.key "文本" "自白")), -- MZ.E9
  .pair (.key "模组" "MZ") (.pair (.key "事件" "MZ.E10") (.key "文本" "连续杀人")), -- MZ.E10
  .pair (.key "模组" "MZ") (.pair (.key "事件" "MZ.E11") (.key "文本" "阴谋活动")), -- MZ.E11
  .pair (.key "模组" "MC") (.pair (.key "事件" "MC.E1") (.key "文本" "不安扩散")), -- MC.E1
  .pair (.key "模组" "MC") (.pair (.key "事件" "MC.E2") (.key "文本" "伪装自杀")), -- MC.E2
  .pair (.key "模组" "MC") (.pair (.key "事件" "MC.E3") (.key "文本" "前兆")), -- MC.E3
  .pair (.key "模组" "MC") (.pair (.key "事件" "MC.E4") (.key "文本" "医院事故")), -- MC.E4
  .pair (.key "模组" "MC") (.pair (.key "事件" "MC.E5") (.key "文本" "可疑信件")), -- MC.E5
  .pair (.key "模组" "MC") (.pair (.key "事件" "MC.E6") (.key "文本" "封锁")), -- MC.E6
  .pair (.key "模组" "MC") (.pair (.key "事件" "MC.E7") (.key "文本" "恐怖袭击")), -- MC.E7
  .pair (.key "模组" "MC") (.pair (.key "事件" "MC.E8") (.key "文本" "猎奇杀人")), -- MC.E8
  .pair (.key "模组" "MC") (.pair (.key "事件" "MC.E9") (.key "文本" "自杀")), -- MC.E9
  .pair (.key "模组" "MC") (.pair (.key "事件" "MC.E10") (.key "文本" "连续杀人")), -- MC.E10
  .pair (.key "模组" "MC") (.pair (.key "事件" "MC.E11") (.key "文本" "银色子弹")), -- MC.E11
  .pair (.key "模组" "HSA") (.pair (.key "事件" "HSA.E1") (.key "文本" "不安扩散")), -- HSA.E1
  .pair (.key "模组" "HSA") (.pair (.key "事件" "HSA.E2") (.key "文本" "亵渎杀人")), -- HSA.E2
  .pair (.key "模组" "HSA") (.pair (.key "事件" "HSA.E3") (.key "文本" "失踪")), -- HSA.E3
  .pair (.key "模组" "HSA") (.pair (.key "事件" "HSA.E4") (.key "文本" "孤守")), -- HSA.E4
  .pair (.key "模组" "HSA") (.pair (.key "事件" "HSA.E5") (.key "文本" "死者默示录")), -- HSA.E5
  .pair (.key "模组" "HSA") (.pair (.key "事件" "HSA.E6") (.key "文本" "污秽溢出")), -- HSA.E6
  .pair (.key "模组" "HSA") (.pair (.key "事件" "HSA.E7") (.key "文本" "疯狂之夜")), -- HSA.E7
  .pair (.key "模组" "HSA") (.pair (.key "事件" "HSA.E8") (.key "文本" "言灵诅咒")), -- HSA.E8
  .pair (.key "模组" "HSA") (.pair (.key "事件" "HSA.E9") (.key "文本" "诅咒活化")), -- HSA.E9
  .pair (.key "模组" "HSA") (.pair (.key "事件" "HSA.E10") (.key "文本" "送葬")), -- HSA.E10
  .pair (.key "模组" "HSA") (.pair (.key "事件" "HSA.E11") (.key "文本" "邪气污染")), -- HSA.E11
  .pair (.key "模组" "WM") (.pair (.key "事件" "WM.E1") (.key "文本" "不安扩散")), -- WM.E1
  .pair (.key "模组" "WM") (.pair (.key "事件" "WM.E2") (.key "文本" "医院事故")), -- WM.E2
  .pair (.key "模组" "WM") (.pair (.key "事件" "WM.E3") (.key "文本" "发现")), -- WM.E3
  .pair (.key "模组" "WM") (.pair (.key "事件" "WM.E4") (.key "文本" "失踪")), -- WM.E4
  .pair (.key "模组" "WM") (.pair (.key "事件" "WM.E5") (.key "文本" "廷达罗斯之嗅")), -- WM.E5
  .pair (.key "模组" "WM") (.pair (.key "事件" "WM.E6") (.key "文本" "暴乱")), -- WM.E6
  .pair (.key "模组" "WM") (.pair (.key "事件" "WM.E7") (.key "文本" "灭绝之火")), -- WM.E7
  .pair (.key "模组" "WM") (.pair (.key "事件" "WM.E8") (.key "文本" "疯狂杀人")), -- WM.E8
  .pair (.key "模组" "WM") (.pair (.key "事件" "WM.E9") (.key "文本" "送葬")), -- WM.E9
  .pair (.key "模组" "WM") (.pair (.key "事件" "WM.E10") (.key "文本" "邪气污染")), -- WM.E10
  .pair (.key "模组" "WM") (.pair (.key "事件" "WM.E11") (.key "文本" "集体自杀")), -- WM.E11
  .pair (.key "模组" "AHR") (.pair (.key "事件" "AHR.E1") (.key "文本" "冲动杀人")), -- AHR.E1
  .pair (.key "模组" "AHR") (.pair (.key "事件" "AHR.E2") (.key "文本" "医院事故")), -- AHR.E2
  .pair (.key "模组" "AHR") (.pair (.key "事件" "AHR.E3") (.key "文本" "奇点")), -- AHR.E3
  .pair (.key "模组" "AHR") (.pair (.key "事件" "AHR.E4") (.key "文本" "次元断层")), -- AHR.E4
  .pair (.key "模组" "AHR") (.pair (.key "事件" "AHR.E5") (.key "文本" "次元歪曲")), -- AHR.E5
  .pair (.key "模组" "AHR") (.pair (.key "事件" "AHR.E6") (.key "文本" "次元转换")), -- AHR.E6
  .pair (.key "模组" "AHR") (.pair (.key "事件" "AHR.E7") (.key "文本" "空想事件")), -- AHR.E7
  .pair (.key "模组" "AHR") (.pair (.key "事件" "AHR.E8") (.key "文本" "绝望之暗")), -- AHR.E8
  .pair (.key "模组" "AHR") (.pair (.key "事件" "AHR.E9") (.key "文本" "遗失物")), -- AHR.E9
  .pair (.key "模组" "AHR") (.pair (.key "事件" "AHR.E10") (.key "文本" "遗言")), -- AHR.E10
  .pair (.key "模组" "AHR") (.pair (.key "事件" "AHR.E11") (.key "文本" "隙间的阳光")), -- AHR.E11
  .pair (.key "模组" "LL") (.pair (.key "事件" "LL.E1") (.key "文本" "不安扩散")), -- LL.E1
  .pair (.key "模组" "LL") (.pair (.key "事件" "LL.E2") (.key "文本" "代行者")), -- LL.E2
  .pair (.key "模组" "LL") (.pair (.key "事件" "LL.E3") (.key "文本" "医院事故")), -- LL.E3
  .pair (.key "模组" "LL") (.pair (.key "事件" "LL.E4") (.key "文本" "失踪")), -- LL.E4
  .pair (.key "模组" "LL") (.pair (.key "事件" "LL.E5") (.key "文本" "希望之光")), -- LL.E5
  .pair (.key "模组" "LL") (.pair (.key "事件" "LL.E6") (.key "文本" "散播")), -- LL.E6
  .pair (.key "模组" "LL") (.pair (.key "事件" "LL.E7") (.key "文本" "绝望之暗")), -- LL.E7
  .pair (.key "模组" "LL") (.pair (.key "事件" "LL.E8") (.key "文本" "自白")), -- LL.E8
  .pair (.key "模组" "LL") (.pair (.key "事件" "LL.E9") (.key "文本" "谋杀")), -- LL.E9
  .pair (.key "模组" "LL") (.pair (.key "事件" "LL.E10") (.key "文本" "遗言")), -- LL.E10
  .pair (.key "模组" "LL") (.pair (.key "事件" "LL.E11") (.key "文本" "骤变"))] -- LL.E11

def actions : V := .many .seq actionT [
  .pair (.key "阵营" "J") (.pair (.key "牌" "斜向移动") (.pair (.n 1) (.pair (.b true) (.key "牌组" "基础")))), -- J.斜向移动
  .pair (.key "阵营" "H") (.pair (.key "牌" "不安+1") (.pair (.n 1) (.pair (.b false) (.key "牌组" "基础")))), -- H.不安+1
  .pair (.key "阵营" "H") (.pair (.key "牌" "竖向移动") (.pair (.n 1) (.pair (.b false) (.key "牌组" "基础")))), -- H.竖向移动
  .pair (.key "阵营" "J") (.pair (.key "牌" "竖向移动") (.pair (.n 1) (.pair (.b false) (.key "牌组" "基础")))), -- J.竖向移动
  .pair (.key "阵营" "H") (.pair (.key "牌" "希望+1") (.pair (.n 1) (.pair (.b false) (.key "牌组" "授予")))), -- H.希望+1
  .pair (.key "阵营" "J") (.pair (.key "牌" "不安+1") (.pair (.n 2) (.pair (.b false) (.key "牌组" "基础")))), -- J.不安+1
  .pair (.key "阵营" "J") (.pair (.key "牌" "禁止友好") (.pair (.n 1) (.pair (.b false) (.key "牌组" "基础")))), -- J.禁止友好
  .pair (.key "阵营" "H") (.pair (.key "牌" "禁止密谋") (.pair (.n 1) (.pair (.b false) (.key "牌组" "基础")))), -- H.禁止密谋
  .pair (.key "阵营" "J") (.pair (.key "牌" "友好+1") (.pair (.n 1) (.pair (.b false) (.key "牌组" "AHR")))), -- J.友好+1
  .pair (.key "阵营" "J") (.pair (.key "牌" "不安-1") (.pair (.n 1) (.pair (.b false) (.key "牌组" "基础")))), -- J.不安-1
  .pair (.key "阵营" "J") (.pair (.key "牌" "密谋+1") (.pair (.n 1) (.pair (.b false) (.key "牌组" "基础")))), -- J.密谋+1
  .pair (.key "阵营" "J") (.pair (.key "牌" "密谋+2") (.pair (.n 1) (.pair (.b true) (.key "牌组" "基础")))), -- J.密谋+2
  .pair (.key "阵营" "H") (.pair (.key "牌" "友好+1") (.pair (.n 1) (.pair (.b false) (.key "牌组" "基础")))), -- H.友好+1
  .pair (.key "阵营" "H") (.pair (.key "牌" "禁止移动") (.pair (.n 1) (.pair (.b true) (.key "牌组" "基础")))), -- H.禁止移动
  .pair (.key "阵营" "H") (.pair (.key "牌" "友好+2") (.pair (.n 1) (.pair (.b true) (.key "牌组" "基础")))), -- H.友好+2
  .pair (.key "阵营" "J") (.pair (.key "牌" "绝望+1") (.pair (.n 1) (.pair (.b true) (.key "牌组" "授予")))), -- J.绝望+1
  .pair (.key "阵营" "H") (.pair (.key "牌" "不安+2") (.pair (.n 1) (.pair (.b true) (.key "牌组" "AHR")))), -- H.不安+2
  .pair (.key "阵营" "J") (.pair (.key "牌" "横向移动") (.pair (.n 1) (.pair (.b false) (.key "牌组" "基础")))), -- J.横向移动
  .pair (.key "阵营" "J") (.pair (.key "牌" "禁止不安") (.pair (.n 1) (.pair (.b false) (.key "牌组" "基础")))), -- J.禁止不安
  .pair (.key "阵营" "H") (.pair (.key "牌" "横向移动") (.pair (.n 1) (.pair (.b false) (.key "牌组" "基础")))), -- H.横向移动
  .pair (.key "阵营" "H") (.pair (.key "牌" "不安-1") (.pair (.n 1) (.pair (.b true) (.key "牌组" "基础"))))] -- H.不安-1

end Rule.Constants
