import Rules.DealLayout

namespace Rule.Finale
open Casting Deal

def questionT := Ty.pair cardT textT
def answerT := Ty.pair questionT roleT
def recordT := Ty.pair roleT .nat
def lettersT := seqT textT
def ownersT := seqT seatT
def messagesT := seqT msgT

def initial : Row :=
  [("letters",.many .seq textT []), ("eligible",.many .seq seatT []),
   ("answered",.many .seq questionT []), ("finaleRecords",.many .seq recordT [])]
def layout : Layout := initial.map fun (k,x) => (k,x.ty)

def heroes := klist "席" ["0","1","2"]
def writer := klist "席" ["J"]
def locked := f "eligible"
def letters := f "letters"
def answered := f "answered"
def resultText (ok : E) := E.cond ok (txt "正确") (txt "错误")
def texts (key : String) (seq : E) := collect key seq textT (text (v key))
def publicMsg (kind : String) (args : E) := E.one .seq (msg seats kind args)
def emptyMsgs := E.empty .seq msgT
def finishMsg (wins : E) :=
  E.cond (empty wins) emptyMsgs (publicMsg "终局" (texts "胜者名" wins))

/-- 字母抽取是 F2 的六个双射，左列是协议标签，右列依席位 0、1、2 排序。 -/
def orders : List (String × List String) :=
  [("ABC",["A","B","C"]), ("ACB",["A","C","B"]), ("BAC",["B","A","C"]),
   ("BCA",["B","C","A"]), ("CAB",["C","A","B"]), ("CBA",["C","B","A"])]
def orderRows : E :=
  .lit (.many .seq (.pair textT lettersT) (orders.map fun (k,xs) =>
    .pair (.key "文本" k) (.many .seq textT (xs.map (V.key "文本")))))

def draw := v "抽取"
def drawDomain := fieldsOf "双射标签" orderRows textT
def drawAssignment := lookup "双射行" orderRows draw (.empty .seq textT)
def drawLetters : E :=
  let a := v "分配"
  let one (s : String) (i : Nat) :=
    E.one .seq (msg (E.one .seq (seat s)) "字母" (.one .seq (get (nth a i) (txt ""))))
  .bind "分配" (.call "LL.分配" draw)
    (.cond (a.size.eq (.n 3)) ((one "0" 0).cat ((one "1" 1).cat (one "2" 2))) emptyMsgs)

def drawLibrary : Library :=
  [⟨"LL.字母消息","抽取",textT,messagesT,drawLetters⟩,
   ⟨"LL.分配","抽取",textT,lettersT,drawAssignment⟩,
   pureDef "LL.双射" lettersT drawDomain]

end Rule.Finale
