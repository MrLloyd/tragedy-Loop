import Rules.FinaleLayout
namespace Rule.Finale
open Casting Deal

def indexed : E :=
  .lit (.many .seq (.pair seatT .nat)
    [.pair (.key "席" "0") (.n 0),.pair (.key "席" "1") (.n 1),.pair (.key "席" "2") (.n 2)])

def letterOf (r : E) := get (.bin .index letters r.second) (txt "")

/-- 资格只在清盘之前计算，此后推理和问答均读取锁定字段。 -/
def suppressedAt (records : E) : E :=
  let r := v "存续"
  both (selected.has (rule "LL.R5")) (anyOf "存续" records
    (both (r.first.eq (role "关键人物")) (lt (.n 0) r.second)))

def suppressed := suppressedAt (f "finaleRecords")
def excludedAt (records : E) : E :=
  let requirements : List (String × String) := [("A","LL.R10"),("B","LL.R11"),("C","LL.R8")]
  let r := v "席与号"
  let enabled := someOf (requirements.map fun (a,k) =>
    both ((letterOf r).eq (txt a)) (selected.has (rule k)))
  .cond (both (moduleIs "LL") (no (suppressedAt records)))
    (fieldsOf "排除席" (keep "席与号" indexed (.pair seatT .nat) enabled) seatT)
    (.empty .seq seatT)

def excluded := excludedAt (f "finaleRecords")

def eligibility := keep "主人公席" heroes seatT (no ((expr "LL.背叛").has (v "主人公席")))

def sole : E :=
  let r := v "席与号"
  let ready := every [moduleIs "LL",no (empty locked),
    no (locked.has r.first), (letterOf r).eq (txt "C")]
  fieldsOf "推理席" (keep "席与号" indexed (.pair seatT .nat) ready) seatT

/-- 日历是有限映射。按日期插入排序，不按总天数分配空间。 -/
def chronological : E :=
  let d := v "待插日"
  let xs := v "已序日"
  let earlier := lt (v "日历行").first d.first
  let small := keep "日历行" xs dayT earlier
  let large := keep "日历行" xs dayT (no earlier)
  .fold "待插日" "已序日" calendar (.empty .seq dayT)
    (small.cat ((E.one .seq d).cat large))

def guess := v "整组"
def deductionOK :=
  (texts "所报" guess).eq (collect "预定" chronological textT (text (dayActor (v "预定"))))

def cOnly := expr "LL.C席"
def cCorrect := E.call "LL.推理判定" guess
def cWinners := E.cond cCorrect cOnly (.empty .seq seatT)
def cAnnouncements : E :=
  let report := publicMsg "C推理" ((texts "独答" cOnly).cat (texts "作答" guess))
  let judged := publicMsg "整组判定" (.one .seq (resultText cCorrect))
  report.cat (judged.cat (finishMsg (.call "LL.推理胜者" guess)))

def reasoning : Library :=
  [⟨"LL.推理消息","整组",seqT cardT,messagesT,cAnnouncements⟩,
   ⟨"LL.推理胜者","整组",seqT cardT,ownersT,cWinners⟩,
   ⟨"LL.推理判定","整组",seqT cardT,.bit,deductionOK⟩,
   pureDef "LL.推理宽度" .nat calendar.size,
   pureDef "LL.推理字母表" (seqT cardT) names,
   pureDef "LL.C席" ownersT sole,
   pureDef "LL.资格" ownersT eligibility,
   pureDef "LL.背叛" ownersT excluded]

/-- 题键只读制作身份。表里两题各自独立，登场、替身及当前世界不增删题目。 -/
def questions : E :=
  let a := v "制作身份"
  let sides := E.cond (present a.second.second)
    (klist "文本" ["表","里"]) (klist "文本" ["单"])
  flat "制作身份" roles questionT
    (collect "题面" sides questionT (.pair a.first (v "题面")))

def ids : E :=
  let rs := collect "身份行" identities roleT (idName (v "身份行"))
  .fold "候选" "身份序" rs (.one .seq (role "平民"))
    (.cond ((v "身份序").has (v "候选")) (v "身份序")
      ((v "身份序").cat (.one .seq (v "候选"))))

def openQuestions := keep "题键" (expr "G9.题键") questionT
  (no (answered.has (v "题键")))
def domain : E :=
  let values := v "备选身份"
  .bind "备选身份" (expr "G9.身份域") (flat "余题" (expr "G9.余题") answerT
    (collect "填答" values answerT (.pair (v "余题") (v "填答"))))

def answer := v "答案"
def answerKey := answer.first

def correct : E :=
  let a := v "题卡"
  let k := answerKey
  let rear := k.second.eq (txt "里")
  let normal := (E.cond rear (get a.second.second a.second.first) a.second.first).eq answer.second
  let alt := every [moduleIs "BTX+",(ex "t").eq (.un .just k.first),answer.second.eq (role "平民")]
  anyOf "题卡" roles (both (a.first.eq k.first) (either normal alt))

def announced : E :=
  publicMsg "作答" (fields [text answerKey.first,answerKey.second,text answer.second])
def rightAnswer := E.call "G9.判定" answer
def mark := E.cond rightAnswer ((E.one .seq answerKey).cat answered) answered
def restAfter := keep "剩余" (expr "G9.余题") questionT (neg (v "剩余") answerKey)
def winners : E :=
  .cond rightAnswer (.cond (empty restAfter) locked (.empty .seq seatT)) writer
def judged : E :=
  (publicMsg "判定" (.one .seq (resultText rightAnswer))).cat
    (finishMsg (.call "G9.胜者" answer))

def ordinary : Library :=
  [⟨"G9.判定消息","答案",answerT,messagesT,judged⟩,
   ⟨"G9.作答消息","答案",answerT,messagesT,announced⟩,
   ⟨"G9.胜者","答案",answerT,ownersT,winners⟩,
   ⟨"G9.已答","答案",answerT,seqT questionT,mark⟩,
   ⟨"G9.判定","答案",answerT,.bit,correct⟩,
   pureDef "G9.资格消息" messagesT (publicMsg "资格" (texts "有资格席" locked)),
   pureDef "G9.无题胜者" ownersT (.cond (empty (expr "G9.余题")) locked (.empty .seq seatT)),
   pureDef "G9.答题域" (seqT answerT) domain,
   pureDef "G9.余题" (seqT questionT) openQuestions,
   pureDef "G9.身份域" (seqT roleT) ids,
   pureDef "G9.题键" (seqT questionT) questions]

def library : Library := drawLibrary ++ reasoning ++ ordinary
def schema : Schema :=
  (layout.map fun (k,t) => ⟨k,t,[(0,.now)],[0]⟩) ++ Casting.schema
def book : Book := ⟨schema,0,library ++ Casting.assignment ++ Casting.catalog⟩

end Rule.Finale
