import Rules.RoundLayout

namespace Rule.Stock
open Casting Deal

def countKeyT := Ty.pair placeT tokenT
def total (rows q : E) :=
  E.fold "扣加项" "数" rows (.n 0)
    (.cond ((v "扣加项").first.eq q) (.bin .add (v "数") (v "扣加项").second) (v "数"))

def balances : E :=
  let q := v "格"
  let isBoard := allBoards.has q.first
  let sum := E.bin .add (sub (total (f "tokens") q) (total (f "removes") q)) (total (f "adds") q)
  let cap := E.cond isBoard
    (.cond (q.second.eq (token "密")) (.cond (lt (.n 3) sum) (.n 3) sum) (.n 0)) sum
  let keys := unique (fieldsOf "涉及格" ((f "tokens").cat (f "adds")) countKeyT)
  flat "格" keys countT (.bind "实际" cap (.cond (lt (.n 0) (v "实际"))
    (.one .seq (q.pair (v "实际"))) (.empty .seq countT)))

def amount (a : E) (k : String) := total (f "tokens") (a.pair (token k))
def count (a : E) (k : String) := amount (fromCard a) k
def friendly (a : E) := E.bin .add (count a "友") (count a "希")
def uneasy (a : E) := E.bin .add (count a "不安") (count a "绝")
def plot (a : E) := sub (.bin .add (amount a "密") (amount a "绝")) (amount a "希")
def localPlot (a : E) := plot (fromCard a)
def listAt (z : E) := keep "人" live cardT ((atArea (v "人")).eq z)
def other (a : E) := keep "他" (listAt (atArea a)) cardT (neg (v "他") a)
def isLive (a : E) := live.has a
def value (a k : E) (n : E) := E.one .seq ((a.pair k).pair n)
def add (a : E) (k : String) (n : Nat) := value (fromCard a) (token k) (.n n)
def request (a : E) (k : String) (n : Nat) (test : E) :=
  E.cond test (add a k n) (.empty .seq countT)
def meter := get (f "meter") (.n 0)
/-- G3 的 U 在有槽分支才求值自然数表达式。 -/
def mapMeter (value : E) := E.cond (present (f "meter")) (.un .just value) (f "meter")
def loss := (f "demands").has (txt "主人公死亡")
def failed := either loss ((f "demands").has (txt "失败"))
def anyDemand := no (empty (f "demands"))
def eventAt := keep "日" calendar dayT ((v "日").first.eq (f "day"))
def blankDay := empty eventAt
def submitT := seqT countT
def noCounts := E.empty .seq countT
def nowId := E.fold "已用号" "待发号" (f "used") (E.field .past "loop").size
  (.cond (le (v "待发号") (v "已用号")) (inc (v "已用号")) (v "待发号"))
def usedNext := (E.one .seq (f "serial")).cat (f "used")
def roots : Library := [pureDef "G3.收支" submitT balances]
end Rule.Stock
