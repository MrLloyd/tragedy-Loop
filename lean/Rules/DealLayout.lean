import Rules.Casting
namespace Rule.Deal
open Casting

def seatT := Ty.key "席"
def actionT := Ty.key "牌"
def zoneT := Ty.key "牌区"
def placeT := Ty.key "位置"
def tokenT := Ty.key "种类"
def locT := Ty.pair cardT areaT
def instanceT := Ty.pair seatT (.pair actionT .nat)
def whereT := Ty.pair zoneT (.opt placeT)
def entryT := Ty.pair instanceT whereT
def witnessT := Ty.pair instanceT (seqT placeT)
def countT := Ty.pair (.pair placeT tokenT) .nat
def msgT := Ty.pair (seqT seatT) (.pair textT (seqT textT))
def playT := Ty.pair (seqT instanceT) (seqT placeT)

/-- 初值中的动态分量由 initialWrites 在初态构造时安装。 -/
def initial : Row :=
  [("loop",.n 1), ("day",.n 0), ("leader",.null seatT), ("henchman",.null areaT),
   ("territory",.null areaT), ("loc",.many .seq locT []), ("dead",.many .seq cardT []),
   ("roleMap",.many .seq ordT []), ("tokens",.many .seq countT []), ("meter",.null .nat),
   ("hasPrev",.b false), ("prevLoc",.many .seq locT []), ("prevDead",.many .seq cardT []),
   ("prevTokens",.many .seq countT []), ("prevMeter",.null .nat),
   ("zones",.many .seq entryT []), ("placedAt",.many .seq witnessT []),
   ("dueGrant",.b false), ("keyDays",.many .seq .nat []),
   ("banAttachment",.b false), ("attached",.many .seq placeT []),
   ("locked",.many .seq cardT []), ("free",.many .seq cardT []),
   ("protection",.many .seq cardT []), ("origins",.many .seq locT []), ("hermit",.b false)]

def layout : Layout := initial.map fun (k,x) => (k,x.ty)
def seat := E.key "席"
def action := E.key "牌"
def zone := E.key "牌区"
def area := E.key "区域"
def pos := E.key "位置"
def token := E.key "种类"
def inc (x : E) := E.bin .add x (.n 1)
def isJ (x : E) := x.eq (seat "J")
def side (x : E) := E.cond (isJ x) (.key "阵营" "J") (.key "阵营" "H")
def seats := E.lit Constants.seats
def boards := E.lit Constants.boards
def msg (who : E) (name : String) (args : E) := who.pair ((txt name).pair args)
def text (x : E) := E.un .text x
def fields (xs : List E) := xs.foldr (fun x l => (E.one .seq x).cat l) (.empty .seq textT)

def lookup (k : String) (xs needle otherwise : E) : E :=
  .fold k ("命中." ++ k) xs otherwise
    (.cond ((v k).first.eq needle) (v k).second (v ("命中." ++ k)))

def fieldsOf (k : String) (xs : E) (t : Ty) := collect k xs t (v k).first

def boardNames := ["医院","神社","都市","学校"]
def characterNames := ["女学生","教主","局外人","小女孩","大人物","住院患者","转校生","妹妹","护士","御神木",
  "情报商","临时工？","AI","UP主","偶像","鉴别员","临时工","媒体人","仙人","军人","医生","刑警","巫女",
  "班长","手下","模仿犯","神灵","幻想","黑猫","上位存在","大小姐","异界人","学者","男学生","职员","教师","从者"]

/-- 有限和的两张嵌入表。位置域含版图，区域域另含远方、移除。 -/
def embedding (sort : String) (xs : List String) : E :=
  .lit (.many .seq (.pair (.key sort) placeT) (xs.map fun x => .pair (.key sort x) (.key "位置" x)))
def fromCard (a : E) := lookup "卡注入" (embedding "卡" characterNames) a (pos "无位置")
def fromArea (z : E) := lookup "区注入" (embedding "区域" (boardNames ++ ["远方","移除"])) z (pos "无位置")
def liveAt (xs gone a : E) := both (no (gone.has a))
  ((klist "区域" ("远方" :: boardNames)).has (lookup "查所在" xs a (area "候场")))
def live := expr "G5.生者"
def liveExpr := keep "验在场" (fieldsOf "取所在" (f "loc") cardT) cardT
  (liveAt (f "loc") (f "dead") (v "验在场"))
def inner := (E.bin .mod (get (f "meter") (.n 0)) (.n 2)).eq (.un .just (.n 1))
/-- G5 在复原后读取、G6 只判狼人/预言家/旅者/邪教徒。此处覆盖能改变这些判定的表里与 MZ.R1。 -/
def dealRole (a : E) : E :=
  .bind "表里" (lookup "查表里" (f "roleMap") a common)
    (.cond (both ((f "y").eq (rule "MZ.R1")) ((f "attached").has (fromCard a)))
      (role "关键人物") (.cond inner (get (v "表里").second (v "表里").first) (v "表里").first))
def isRole (a : E) (s : String) := (dealRole a).eq (role s)

def rawCount (a k : E) := lookup "点筹" (f "tokens") ((fromCard a).pair k) (.n 0)
def variety (a : E) : E :=
  let ks := klist "种类" ["友","不安","密","护","希","绝"]
  (keep "筹种" ks tokenT (lt (.n 0) (rawCount a (v "筹种")))).size

/-- G2 生、死及世界覆盖，调用方先保证参数在实体域 C 中。 -/
def current (a : E) : E :=
  let x := v "当前对象"
  let raw := v "未修正"
  let anxiety := E.bin .add (rawCount x (token "不安")) (rawCount x (token "绝"))
  let btx := every [raw.eq (role "平民"), either (owns "BTX.R8") (owns "BTX+.R8"), le (.n 3) anxiety]
  let ahr := every [owns "AHR.R10", inner, (klist "身份" ["平民","因果残片"]).has raw, le (.n 2) (variety x)]
  let zombie := every [((f "y").eq (rule "HSA.R1")), (f "dead").has x,
    (klist "身份" ["平民","胆小鬼","纸老虎"]).has raw]
  .bind "当前对象" a (.bind "未修正" (dealRole x)
    (.cond (both (liveAt (f "loc") (f "dead") x) (either btx ahr))
      (role "杀人狂") (.cond zombie (role "丧尸") raw)))

/-- MZ.I7 可照实揭示，替名只来自制作身份 f₀(A)。不读取现身份、在场状态
    或模组全集。多张制作卡有同一身份时仅产生一个同名声明。 -/
def ninjaNames : E :=
  let face := (v "制作身份").second.first
  let alternative := no ((klist "身份" ["平民","忍者"]).has (v "替名"))
  let assigned := collect "制作身份" roles roleT face
  (E.one .seq (role "忍者")).cat (unique (keep "替名" assigned roleT alternative))

end Rule.Deal
