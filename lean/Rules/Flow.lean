import Rules.History
import Rules.Deal
import Rules.Finale

namespace Rule.Flow
open Casting Deal History
abbrev Node := Machine.Node
abbrev Exit := Machine.Exit
abbrev Patch := List (String × E)
def unitArg := E.b true
def x := v "输入"
def grantOne := E.one .seq
def silent := E.empty .seq msgT
def phase (s : String) : String × E := ("phase",txt s)
def jump (k : String) : Exit := .push (.unit ⟨k,[]⟩)
def next (k : String) : List (E × Exit) := [(.b true,jump k)]
def fork (g : E) (a b : String) : List (E × Exit) := [(g,jump a),(no g,jump b)]
def patch (ws : List Write) (a : E := .b true) : Patch := ws.map fun w => (w.field,.call w.root a)
def std (k : String) (p : Nat) (us : Patch) (ms : E) (es : List (E × Exit))
    (o : Machine.Offer := .auto) (tag : String := "") (talk : E := discussion)
    (guard : E := .b true) : Node :=
  ⟨k,p,guard,talk,tag,o,⟨us,ms,es,[]⟩⟩

def ordinaryExit (winner : E) (otherwise : String) : List (E × Exit) :=
  [(empty winner,jump otherwise),(no (empty winner),.endGame winner)]
def endingPhase (winner : E) (otherwise : String) : String × E :=
  ("phase",.cond (empty winner) (txt otherwise) (txt "终局"))

def auxiliary : Row :=
  [("phase",.key "文本" "开局"),("answer",.null Finale.answerT),("blocked",.many .seq areaT []),
   ("死亡",.many .seq cardT []),("沟通",.many .seq cardT []),("settledLoc",.many .seq locT [])]

def answer := get (f "answer") (.pair (.pair (card "") (txt "")) (role ""))
def judged := E.call "G9.胜者" answer
def locked := f "eligible"
def deduction := E.call "LL.推理胜者" x
def skip := expr "G9.无题胜者"
def resetLoc :=
  let a := v "题卡"
  let z := E.cond (a.first.eq (card "手下")) (f "henchman") (castOrigin a)
  collect "题卡" roster locT (a.first.pair (get z (area "候场")))
def resetInfo :=
  let q := v "复原项"
  let names := flat "复原项" resetLoc textT (fields [text q.first,text q.second])
  (expr "G9.资格消息").cat ((Finale.publicMsg "复原" names).cat (Finale.finishMsg skip))

/-- G9 清除生效中的基础修正与待授牌。手下初区、资格和放置见证保持原值。 -/
def retire : Patch :=
  [("locked",expr "G5.清限"),("free",expr "G5.清限"),("protection",expr "G5.清限"),
   ("origins",expr "G5.清视作"),("hermit",expr "G5.清远行"),("keyDays",expr "G5.清密钥"),
   ("banAttachment",expr "G5.清禁附着"),("dueGrant",expr "G6.清到期")]

def duel : List Node :=
  [std "决战准备" 90
    ([endingPhase skip "答题",("loc",resetLoc),("dead",expr "G5.清死"),("tokens",expr "G5.清筹"),
      ("roleMap",expr "G5.初始身份"),("meter",expr "G5.初槽"),("attached",expr "G5.清附着"),
      ("blocked",.empty .seq areaT),("answered",.empty .seq Finale.questionT)] ++ retire)
    resetInfo (ordinaryExit skip "答题") (talk := discussion),
   std "答题" 91 [("answer",.un .just x)] (.call "G9.作答消息" x) (next "判定")
     (.select locked (expr "G9.答题域")) "answer" locked,
   std "判定" 92 [("answered",.call "G9.已答" answer),endingPhase judged "答题",("answer",.lit (.null Finale.answerT))]
     (.call "G9.判定消息" answer) (ordinaryExit judged "答题") (talk := locked),
   std "整组推理" 93 [endingPhase deduction "决战准备"] (.call "LL.推理消息" x)
     (ordinaryExit deduction "决战准备") (.words (expr "LL.C席") (expr "LL.推理宽度") (expr "LL.推理字母表"))
     "deduction" discussion]

def needDraw := both (moduleIs "LL") ((f "loop").eq (.n 1))
def hand := seen "手下"
def openD := (f "d").eq (.un .just (.n 1))
def start : List Node :=
  [std "首队长" 1 [("leader",.call "G5.首队长" x)] silent (next "轮前")
     (.select people people) "leader" people,
   std "轮前" 2 [("phase",.cond hand (f "phase") (txt "商议"))] silent
     ([(hand,jump "手下初区"),(both (no hand) needDraw,jump "字母"),
       (both (no hand) (no needDraw),jump "商议")]) (talk := people),
   std "手下初区" 3 [("henchman",.call "G5.手下" x),phase "商议"]
     (grantOne (msg author "初区" (fields [text x]))) (fork needDraw "字母" "商议")
     (.select author boards) "area",
   std "字母" 4 [("letters",.call "LL.分配" x)] (.call "LL.字母消息" x) (next "商议")
     (.draw (expr "LL.双射")) "draw" people,
   std "商议" 5 [("phase",.cond x (txt "决战准备") (txt "复原")),
       ("day",.cond x (f "day") (.n 1)),("eligible",.cond x people locked)]
     (grantOne (msg people "商议" (fields [.cond x (txt "一致放弃") (txt "未一致")])))
     (fork x "决战准备" "复原") (.select people (.lit (.many .seq .bit [.b false,.b true]))) "vote" people openD,
   std "商议" 5 [phase "复原",("day",.n 1)] silent (next "复原") (talk := people) (guard := no openD),
   { key := "复原", point := 6, talk := discussion,
     effect := ⟨patch giveWrites,expr "G6.发牌消息",next "轮初强制",phase "轮初" :: patch restoreWrites⟩ }]

def slots : List (Nat × List String) :=
  [(0,initialWrites.map Write.field),(1,["leader"]),(2,["phase"]),(3,["henchman","phase"]),
   (4,["letters"]),(5,["phase","day","eligible"]),(6,"phase"::(restoreWrites ++ giveWrites).map Write.field),
   (90,["phase","loc","dead","tokens","roleMap","meter","attached","blocked","answered"] ++ retire.map Prod.fst),
   (91,["answer"]),(92,["answered","phase","answer"]),(93,["phase"])]

def fieldsFor (app : Row) (access : List (Nat × List String)) : Schema :=
  let reads := access.flatMap fun (p,_) => [(p,View.now),(p,View.frozen),(p,View.past)]
  let fixed := Casting.layout.map fun (k,t) => Field.mk k t reads []
  fixed ++ app.map fun (k,u) => ⟨k,u.ty,reads,(access.filter fun e => e.2.contains k).map Prod.fst⟩
def seed := Deal.initial ++ Finale.initial ++ auxiliary
def library := History.library ++ Finale.library ++ Deal.library

def assemble (extras : List Node) (more : Library) (row : Row) (access : List (Nat × List String)) :
    Machine.Program :=
  ⟨fieldsFor (seed ++ row) (slots ++ access),more ++ library,start ++ duel ++ extras,publish⟩

def beginGame (p : Machine.Program) (extra : Row) (c : Lean.Json) : Result Machine.State := do
  let r ← Casting.parse c
  let base := r ++ seed ++ extra
  let s : Snapshot := ⟨base,base,[],[]⟩
  let vals ← initialWrites.mapM fun w => do
    writeCheck ⟨p.schema,0,p.library⟩ w
    let val ← eval p.library (restrict p.schema 0 s) [] (expr w.root)
    return (w.field,val)
  let init ← install p.schema 0 s vals
  return ⟨init.now,.live (.run ⟨"首队长",[]⟩) [],[]⟩

end Rule.Flow
