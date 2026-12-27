import Rules.Deal
import Space.Binding
open Rule Lean
namespace DealTest

def sch := Casting.schema ++ (("blocked",Casting.seqT Casting.areaT)::Deal.layout).map
  (fun (k,t) => Field.mk k t [(0,.now)] [0])
def book : Book := ⟨sch,0,Deal.library⟩
def unitV := V.b true
def ask (s : Snapshot) (name : String) (arg := unitV) : IO V :=
  IO.ofExcept (query sch 0 book.library s name arg)
def commit (s : Snapshot) (ws : List Write) (a := unitV) := IO.ofExcept (book.commit s ws a)
def set (s : Snapshot) (name : String) (v : V) : Snapshot := {s with now := overwrite s.now name v}
def seq (t : Ty) (xs : List V) := V.many .seq t xs
def values (v : V) : IO (List V) := do
  let .many .seq _ xs := v | throw (IO.userError s!"预期序列 {repr v}")
  return xs
def ensure (p : Bool) (msg : String) : IO Unit := unless p do throw (IO.userError msg)
def who := V.key "席"
def pos := V.key "位置"
def card := V.key "卡"
def act := V.key "牌"
def area := V.key "区域"
def role (r : String) := V.pair (.key "身份" r) (.null Casting.roleT)
def inst (p a : String) (n := 1) := V.pair (who p) (.pair (act a) (.n n))
def whereAt (name : String) (z : Option String := none) :=
  V.pair (.key "牌区" name) ((z.map (V.just ∘ pos)).getD (.null Deal.placeT))
def showAt (p a z : String) (n := 1) := (inst p a n).pair (whereAt "明置" (some z))
def field (s : Snapshot) (k : String) : IO V := IO.ofExcept (need k (s.now.lookup k))
def entries (s : Snapshot) := do values (← field s "zones")
def hand (s : Snapshot) (p : String) := do values (← ask s "G6.手牌" (who p))
def targets (s : Snapshot) (p : String) := do values (← ask s "G6.落点" (who p))
def init (j : Json) : IO Snapshot := do
  let r ← IO.ofExcept (Casting.parse j)
  let s ← commit ⟨r ++ Deal.initial ++ [("blocked",seq Casting.areaT [])],[],[],[]⟩ Deal.initialWrites
  let s ← commit s [⟨"leader","G5.首队长"⟩] (who "2")
  let s ← commit s Deal.restoreWrites
  ensure ((← field s "day") == .n 1) "复原日"
  return s

def board (s : Snapshot) (xs : List (String × String × String)) : Snapshot :=
  let loc := seq Deal.locT (xs.map fun (a,z,_) => .pair (card a) (area z))
  let ids := seq Casting.ordT (xs.map fun (a,_,r) => .pair (card a) (role r))
  set (set s "loc" loc) "roleMap" ids
def zones (s : Snapshot) (xs : List V) := set s "zones" (seq Deal.entryT xs)
def delta (a k : String) (n : Nat) := V.pair (.pair (pos a) (.key "种类" k)) (.n n)

def place (s : Snapshot) (p : String) (hs zs : List V) : IO Snapshot := do
  let .n q ← ask s "G6.张数" (who p) | throw (IO.userError "无张数")
  let h ← hand s p
  let z ← targets s p
  let d := (Space.Domain.choose q h).cross (.inject q z)
  ensure ((d.nth? 0).isSome && d.accepts (hs ++ zs)) s!"非法放置 {p} {repr h} {repr z}"
  let arg := V.pair (seq Deal.instanceT hs) (seq Deal.placeT zs)
  let [.pair recipients (.pair (.key "文本" "暗置") (.many .seq _ args))] ←
    values (← ask s "G6.暗置消息" arg) | throw (IO.userError "无暗置信")
  ensure (recipients == seq Deal.seatT [who p] && args.length == q*3) "暗置泄漏"
  let t ← commit s Deal.placeWrites arg
  for (h,z) in hs.zip zs do
    let loc := V.pair (.key "牌区" "暗置") (.just z)
    ensure ((← entries t).contains (.pair h loc)) "暗置未提交"
  return t

def oneDay (s : Snapshot) : IO Snapshot := do
  let s ← place s "J" [inst "J" "竖向移动",inst "J" "不安+1",inst "J" "密谋+1"]
    [pos "医生",pos "职员",pos "学校"]
  ensure ((← targets s "2").contains (pos "学校")) "主人公不应被 J 占位排除"
  let s ← place s "2" [inst "2" "禁止密谋"] [pos "学校"]
  ensure (!(← targets s "0").contains (pos "学校")) "主人公未排除旧占位"
  let s ← place s "0" [inst "0" "友好+1"] [pos "医生"]
  let s ← place s "1" [inst "1" "不安+1"] [pos "职员"]
  ensure ((← values (← field s "placedAt")).length == 6) "落点证据"
  let s ← commit s Deal.revealWrites
  ensure ((← values (← ask s "G6.明牌")).length == 6) "翻开"
  ensure ((← ask s "G6.移动") == seq Deal.locT [.pair (card "医生") (area "都市")]) "竖移"
  let ds ← values (← ask s "G6.增加" (seq Deal.placeT []))
  ensure (ds.count (delta "职员" "不安" 1) == 2 && ds.contains (delta "医生" "友" 1)
      && ds.length == 3) s!"增量重数 {repr ds}"
  let s ← commit s Deal.recoverWrites
  ensure ((← hand s "2").contains (inst "2" "禁止密谋")) "禁密未回手"
  ensure ((← field s "placedAt") == seq Deal.witnessT []) "清证"
  return s

def consecutive (j : Json) : IO Unit := do
  let .obj t := j | throw (IO.userError "FS")
  let j := Json.obj (t.insert compare "days" (toJson (2:Nat)))
  let s ← init j
  let s ← commit s Deal.giveWrites
  for (i,p) in [(0,"2"),(1,"0"),(2,"1")] do
    ensure ((← ask s "G5.轮值" (.n i)) == who p) "轮值错误"
  let t ← oneDay s
  let u ← commit t [⟨"day","G5.下一日"⟩]
  let w ← oneDay u
  ensure ((← field w "day") == .n 2 && (← entries s) == (← entries w)) "两日普通牌应全回手"
  IO.println "FS 两日牌区子轨迹，8 次合法域、12 组位置证据、禁密同号回手复用"

def point (a z : String) := V.pair (card a) (area z)
def loc (xs : List (String × String)) := seq Deal.locT (xs.map fun (a,z) => point a z)
def change (s : Snapshot) (k : String) (xs : List String) := set s k (seq Casting.cardT (xs.map card))
def active (s : Snapshot) (moves : V) (follow : V := .null Casting.cardT) : IO (List V) := do
  values (← ask s "G2.移位" (.pair moves follow))

def movement (s : Snapshot) : IO Unit := do
  let p := board s [("大人物","学校","平民"),("大小姐","学校","平民"),("从者","学校","平民"),
    ("巫女","神社","平民"),("仙人","神社","平民")]
  let moves := loc [("大人物","医院"),("大小姐","都市"),("巫女","都市"),("从者","神社"),("仙人","远方")]
  let picked := V.just (card "大小姐")
  ensure ((← ask p "G2.跟随" moves) == seq (.opt Casting.cardT) [.just (card "大人物"),picked]) "从者域"
  let after ← active p moves picked
  ensure (after.contains (point "从者" "都市") && after.contains (point "巫女" "神社") &&
    after.contains (point "仙人" "神社")) "跟随与禁行"
  let q := set (change p "free" ["巫女"]) "hermit" (.b true)
  let after ← active q moves picked
  ensure (after.contains (point "巫女" "都市") && after.contains (point "仙人" "远方")) "免禁与仙人"
  let blocked := set q "blocked" (seq Casting.areaT [area "学校"])
  ensure ((← ask blocked "G2.跟随" moves) == seq (.opt Casting.cardT) [.null Casting.cardT]) "起点封锁"
  let conflict := loc [("大人物","医院"),("大人物","学校")]
  ensure ((← ask p "G2.相容" conflict) == .b false &&
    (← ask p "G2.跟随" conflict) == seq (.opt Casting.cardT) []) "Q3 异地"
  ensure ((← ask p "G2.相容" (loc [("大人物","医院"),("大人物","医院")])) == .b true) "Q3 同地"
  let axis := zones p [showAt "0" "横向移动" "巫女",showAt "J" "竖向移动" "巫女"]
  ensure ((← ask axis "G6.移动") == loc [("巫女","都市")]) "横竖合斜"
  let axis := zones p [showAt "0" "横向移动" "巫女",showAt "J" "横向移动" "巫女"]
  ensure ((← ask axis "G6.移动") == loc [("巫女","医院")]) "同方向一次"
  let axis := set (zones p [showAt "0" "横向移动" "巫女",showAt "J" "禁止友好" "巫女"])
    "x" (seq Casting.ruleT [.key "规则" "MZ.R7"])
  ensure ((← ask axis "G6.移动") == loc []) "MZ 禁友兼禁移"
  IO.println "G2 保护、从者多选、禁行、封锁、免禁、仙人、同异地及方向合成"

def plus (s : Snapshot) (ignored : List V := []) := do
  values (← ask s "G6.增加" (seq Deal.placeT ignored))
def effects (s : Snapshot) : IO Unit := do
  let p := board s [("医生","医院","邪教徒"),("幻想","医院","时间旅者")]
  let q := zones p [showAt "J" "密谋+1" "医院",showAt "0" "禁止密谋" "医院",showAt "1" "禁止密谋" "医生"]
  let labels ← values (← ask q "G6.邪教标签")
  let both := seq Casting.textT (["医生","医院","医院","医生",";"].map (V.key "文本"))
  ensure (labels.length == 4 && labels.contains both) "邪教徒非空子集及放弃"
  ensure ((← ask q "G6.解无视" both) == seq Deal.placeT [pos "医院",pos "医生"]) "重取无视"
  for (m,n,ban) in [("BTX",0,false),("WM",2,false),("WM",3,true)] do
    let t := set (set q "m" (.key "模组" m)) "meter" (.just (.n n))
    ensure ((← plus t).contains (delta "医院" "密" 1) == !ban) "禁密张数/WM 阈值"
    ensure ((← plus t [pos "医院"]).contains (delta "医院" "密" 1)) "无视禁密"
  let q := zones p [showAt "J" "禁止友好" "医院",showAt "0" "友好+2" "医院"]
  ensure ((← plus q).isEmpty) "幻想旅者不无视版图禁友"
  let q := zones p [showAt "J" "禁止友好" "幻想",showAt "0" "友好+2" "医院"]
  ensure ((← plus q) == [delta "幻想" "友" 2]) "旅者只无视自身禁友"
  let q := zones p [showAt "J" "禁止不安" "医生",showAt "0" "不安-1" "医生"]
  ensure ((← ask q "G6.减少" (seq Deal.placeT [])) == seq Deal.countT []) "禁止减少"
  let q := zones p [showAt "J" "禁止友好" "医生",showAt "0" "希望+1" "医生",
    showAt "1" "希望+1" "医院"]
  ensure ((← plus q) == [delta "幻想" "友" 1]) "多希改友"
  let r ← commit q Deal.recoverWrites
  ensure ((← hand r "0").contains (inst "0" "希望+1") && (← hand r "1").contains (inst "1" "希望+1")) "多希回手"
  let q := zones p [showAt "J" "禁止友好" "医生",showAt "0" "希望+1" "医生",
    .pair (inst "1" "希望+1") (whereAt "手中")]
  ensure ((← plus q) == [delta "医生" "希" 1]) "单希不受禁友"
  let r ← commit q Deal.recoverWrites
  ensure ((← entries r).contains (.pair (inst "1" "希望+1") (whereAt "除外"))) "单希全除外"
  let t ← commit (set r "dueGrant" (.b true)) Deal.giveWrites
  ensure ((← hand t "1").contains (inst "1" "希望+1" 2) &&
    (← entries t).contains (.pair (inst "1" "希望+1") (whereAt "除外"))) "再授新号"
  IO.println "邪教徒域与逆像、WM 禁密、幻想旅者、减少、单希除外、多希改友、再授新号"

def recovery (s : Snapshot) : IO Unit := do
  let fixed : List (String × List String × List String) :=
    [("J",["竖向移动","不安+1","禁止友好","友好+1","不安-1","密谋+1","横向移动","禁止不安"],
       ["斜向移动","密谋+2","绝望+1"]),
     ("0",["不安+1","竖向移动","禁止密谋","友好+1","横向移动"],
       ["禁止移动","友好+2","不安+2","不安-1"])]
  let rows := fixed.flatMap fun (p,h,u) => (h ++ u).map fun a => showAt p a "学校"
  let t ← commit (zones s rows) Deal.recoverWrites
  let all ← entries t
  ensure (all.length == 20) "余下 20 种牌"
  for (p,h,u) in fixed do
    for k in h do ensure (all.contains (.pair (inst p k) (whereAt "手中"))) s!"未回手 {p}/{k}"
    for k in u do ensure (all.contains (.pair (inst p k) (whereAt "已用"))) s!"未入已用 {p}/{k}"
  IO.println "全部 21 项去向，包括按原主区分不安-1 限牌"

def matrix : IO Unit := do
  IO.ofExcept book.audit
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "缺配置")
  for j in rows do
    let m ← IO.ofExcept (j.getObjValAs? String "m")
    let s ← init j
    let ms ← values (← ask s "G6.发牌消息")
    let t ← commit s Deal.giveWrites
    let h := (← hand t "1").length
    let a := (← hand t "J").length
    let extra := m == "AHR"
    ensure (h == (if extra || m == "LL" then 9 else 8) && a == (if extra then 12 else 10)) s!"发牌 {m} {h} {a}"
    ensure (ms.length == (if extra then 5 else if m == "LL" then 7 else 4)) "发牌消息"
    for p in ["J","0","1","2"] do
      let n := if p == "J" then 3 else 1
      let d := (Space.Domain.choose n (← hand t p)).cross (.inject n (← targets t p))
      ensure ((d.nth? 0).isSome) "放置域为空"
    IO.println s!"{m} J {a} H {h} 消息 {ms.length}"
  consecutive rows[0]!
  let base ← init rows[0]!
  movement base
  effects base
  recovery base

end DealTest
def main := DealTest.matrix
