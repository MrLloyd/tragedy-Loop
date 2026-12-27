import Rules.Finale
import Calculus.Laws
open Rule Lean

namespace FinaleTest

def expect (p : Bool) (name : String) : IO Unit :=
  unless p do throw (IO.userError name)

def seat := V.key "席"
def role := V.key "身份"
def card := V.key "卡"
def txt := V.key "文本"
def group (ss : List String) := V.many .seq Deal.seatT (ss.map seat)
def sequence (ss : List String) := V.many .seq Casting.textT (ss.map txt)
def answer (a k r : String) := V.pair (.pair (card a) (txt k)) (role r)
def heroes := ["0","1","2"]

def probe (r : Row) (key : String) (x : V := .b true) : IO V :=
  IO.ofExcept (query Finale.schema 0 Finale.book.library ⟨r,[],[],[]⟩ key x)

def series (r : Row) (key : String) (x : V := .b true) : IO (List V) := do
  let .many .seq _ xs ← probe r key x | throw (IO.userError ("序列 " ++ key))
  return xs

def messages (r : Row) (key : String) (x : V) : IO (List Machine.Message) := do
  IO.ofExcept (Machine.messages (← probe r key x))

def resolve (row : Row) (k : String) (x : V) : Row := overwrite row k x

def drawTests (r : Row) : IO Unit := do
  let domain ← series r "LL.双射"
  expect (domain == ["ABC","ACB","BAC","BCA","CAB","CBA"].map txt) "双射域"
  let p : Machine.Program :=
    { schema := Finale.schema, library := Finale.book.library
      nodes := [{ key := "抽取", point := 0, offer := .draw (.call "LL.双射" (.b true))
                  effect := {patch := [("letters",.call "LL.分配" (.var "输入"))]
                             messages := .call "LL.字母消息" (.var "输入")
                             exits := [(.b true,.push (.unit ⟨"后续",[]⟩))]} }] }
  let s : Machine.State := ⟨r,.live (.run ⟨"抽取",[]⟩) [],[]⟩
  let ls ← IO.ofExcept (Machine.enabled p s)
  expect (ls == domain.map (fun v => Machine.Label.mk .draw [v])) "真实抽取标签"
  for l in ls do
    let [.key _ order] := l.values | throw (IO.userError "非双射")
    let values := order.toList.map (fun a => String.singleton a)
    let t ← IO.ofExcept (Machine.step p s l)
    expect (t.now.lookup "letters" == some (sequence values)) "字母写入"
    for (seat,value) in heroes.zip values do
      expect (Machine.observe t seat 1 == some [("字母",[value])] && Machine.observe t seat 0 == some [])
        "字母校验或历史泄露"
    expect (Machine.observe t "J" 1 == some [] && Machine.observe t "J" 2 == none) "剧作家或未来信息"
  let .error _ := Machine.step p s ⟨.draw,[txt "AAB"]⟩ | throw (IO.userError "重复字母未拒绝")
  IO.println "LL 六抽取、逐席观察、历史截回、重复字母拒绝通过"

def fsTests (row : Row) : IO Unit := do
  let mut r := resolve row "eligible" (group heroes)
  let answers := [answer "医生" "单" "亲友",answer "职员" "单" "主谋",
    answer "男学生" "单" "传谣人",answer "女学生" "单" "平民"]
  let first ← series r "G9.答题域"
  expect (first.length == 36 && first.eraseDups.length == 36) "FS 首答域"
  for x in first do
    expect ((← probe r "G9.判定" x) == .b (answers.contains x)) "首答正解"
    let expected := if answers.contains x then [] else ["J"]
    expect ((← probe r "G9.胜者" x) == group expected) "首答终局"
  let wrong := answer "医生" "单" "平民"
  let m ← messages r "G9.判定消息" wrong
  expect (Machine.project "J" m == [("判定",["错误"]),("终局",["J"])]) "错答输出"
  for (a,i) in answers.zipIdx do
    let before ← series r "G9.答题域"
    expect (before.length == 36-9*i && before.contains a) "题域次序"
    let w ← probe r "G9.胜者" a
    expect (w == group (if i == 3 then heroes else [])) "普通答题结尾"
    r := resolve r "answered" (← probe r "G9.已答" a)
  expect ((← series r "G9.答题域").isEmpty && (← probe r "G9.无题胜者") == group heroes) "全部答完"
  IO.println "FS 首答 36 项及 36→27→18→9→0、正确与错误结尾通过"

def llTests (row : Row) : IO Unit := do
  let mut r := resolve row "letters" (← probe row "LL.分配" (txt "BCA"))
  let eligibility ← probe r "LL.资格"
  expect (eligibility == group ["0","2"]) "LL 资格"
  r := resolve r "eligible" eligibility
  expect ((← probe r "LL.C席") == group ["1"]) "C 席"
  let alphabet ← series r "LL.推理字母表"
  expect (alphabet.length == 6 && (← probe r "LL.推理宽度") == .n 1) "推理规模"
  for a in alphabet do
    let choice := V.many .seq Casting.cardT [a]
    let correct := a == card "医生"
    expect ((← probe r "LL.推理判定" choice) == .b correct &&
      (← probe r "LL.推理胜者" choice) == group (if correct then ["1"] else [])) "推理结尾"
    let .key _ name := a | throw (IO.userError "非卡")
    let ms ← messages r "LL.推理消息" choice
    let expected := [("C推理",["1",name]),("整组判定",[if correct then "正确" else "错误"])] ++
      (if correct then [("终局",["1"])] else [])
    for s in "J"::heroes do
      expect (Machine.project s ms == expected) "整组判定泄露"
  let dual := resolve r "x" (.many .seq Casting.ruleT [(.key "规则" "LL.R8"),(.key "规则" "LL.R11")])
  expect ((← probe dual "LL.资格") == group ["2"]) "R8 与 R11"
  let suppressed := resolve (resolve dual "y" (.key "规则" "LL.R5")) "finaleRecords"
    (.many .seq Finale.recordT [.pair (role "关键人物") (.n 1)])
  let all ← probe suppressed "LL.资格"
  expect (all == group heroes && (← probe (resolve suppressed "eligible" all) "LL.C席") == group [])
    "最终计划压制"
  IO.println "LL 资格、全组六个选择、两结尾、无逐项反馈与资格压制通过"

def ahrTests (row : Row) : IO Unit := do
  let keys ← series row "G9.题键"
  let expected := [("医生","表","强迫症"),("医生","里","关键人物"),("职员","单","提线木偶"),("刑警","单","提线木偶"),
    ("巫女","单","叙述者"),("护士","表","关键人物"),("护士","里","主谋"),("男学生","表","传谣人"),
    ("男学生","里","杀人狂"),("女学生","单","爱丽丝")]
  expect (keys == expected.map fun (k,side,_) => V.pair (card k) (txt side)) "AHR 题面"
  for (k,side,x) in expected do
    expect ((← probe row "G9.判定" (answer k side x)) == .b true) "AHR 制作身份"
  expect ((← probe row "G9.判定" (answer "医生" "表" "关键人物")) == .b false) "AHR 表里混淆"
  IO.println "AHR 十个题面、正解与表里混淆负测通过"

def set (j : Json) (k : String) (x : Json) : Json :=
  match j with | .obj t => .obj (t.insert compare k x) | _ => j

def multiDay (config : Json) : IO Unit := do
  let day := fun (date : Nat) (title event actor : String) => Json.mkObj
    [("day",toJson date),("title",toJson title),("note",.str ""),("event",toJson event),
      ("actor",toJson actor),("secret",.str "")]
  let calendar := [day 2 "不安扩散" "LL.E1" "职员",day 1 "医院事故" "LL.E3" "医生"]
  let config' := set (set config "days" (toJson 2)) "calendar" (toJson calendar)
  let row := Finale.initial ++ (← IO.ofExcept (Casting.parse config'))
  let r := resolve (resolve row "letters" (sequence ["B","C","A"])) "eligible" (group ["0","2"])
  let alphabet ← series r "LL.推理字母表"
  expect (alphabet.length == 6 && (← probe r "LL.推理宽度") == .n 2) "双日推理规模"
  let mut good := 0
  for x in alphabet do
    for y in alphabet do
      let choice := V.many .seq Casting.cardT [x,y]
      let ok := x == card "医生" && y == card "职员"
      let ms ← messages r "LL.推理消息" choice
      let .key _ first := x | throw (IO.userError "无卡名")
      let .key _ second := y | throw (IO.userError "无卡名")
      let expected := [("C推理",["1",first,second]),("整组判定",[if ok then "正确" else "错误"])] ++
        (if ok then [("终局",["1"])] else [])
      for s in "J"::heroes do
        expect (Machine.project s ms == expected) "双日 C 推理消息或额外反馈"
      if ok then good := good+1
  expect (good == 1) "双日正解数量"
  IO.println "LL 逆序双日制作全部 36 项、四席整组反馈与终局通过"

def run : IO Unit := do
  IO.ofExcept Finale.book.audit
  let .ok (.arr rows) := Json.parse (← IO.FS.readFile "tests/configs.json") | throw (IO.userError "缺制作")
  for j in rows do
    let r := Finale.initial ++ (← IO.ofExcept (Casting.parse j))
    let m ← IO.ofExcept (j.getObjValAs? String "m")
    if m == "FS" then fsTests r
    if m == "LL" then drawTests r; llTests r; multiDay j
    if m == "AHR" then ahrTests r
    if m == "BTX+" then
      let some (.just (.key _ t)) := r.lookup "extra.t" | throw (IO.userError "未给 t")
      for x in ["平民","因果残片"] do
        expect ((← probe r "G9.判定" (answer t "单" x)) == .b true) "因果残片双解"
    let keys ← series r "G9.题键"
    let candidates ← series r "G9.身份域"
    let all ← series r "G9.答题域"
    expect (keys.length * candidates.length == all.length && keys.eraseDups.length == keys.length &&
      candidates.eraseDups.length == candidates.length) "乘积缺项"
    IO.println s!"{m} {keys.length} × {candidates.length} = {all.length}"
end FinaleTest

def main := FinaleTest.run
