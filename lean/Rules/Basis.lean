import Rules.CastingExpr
namespace Rule.Basis
open Casting

/-- 整数 a-b。每个算术构造都将一侧化为 0，负数的除法取向下整除。 -/
def intT := Ty.pair .nat .nat
def natPair (a b : E) := E.pair (sub a b) (sub b a)
def add := E.bin .add
def mul := E.bin .mul
def negate (a : E) := a.second.pair a.first
def plus (a b : E) := natPair (add a.first b.first) (add a.second b.second)
def minus (a b : E) := plus a (negate b)
def times (a b : E) := natPair (add (mul a.first b.first) (mul a.second b.second))
  (add (mul a.second b.first) (mul a.first b.second))
def below (a b : E) := le (add a.first b.second) (add b.first a.second)
def divMod (x d : E) :=
  let r := v "除数"
  let n := natPair x.first x.second
  let ceil := sub (add n.second r) (.n 1)
  let q := E.pair (get (.bin .div n.first r) (.n 0)) (get (.bin .div ceil r) (.n 0))
  let rest := minus n (times (v "商") (r.pair (.n 0)))
  E.bind "除数" d (.cond (r.eq (.n 0)) (.lit (.null (.pair intT .nat)))
    (.bind "商" q (.un .just ((v "商").pair rest.first))))
def interval (a b : E) :=
  let n := E.cond (below a b) (add (minus b a).first (.n 1)) (.n 0)
  collect "位" (.un .range n) intT (plus a ((v "位").pair (.n 0)))
def extreme (lower : Bool) (xs : E) :=
  let x := v "当前数"
  let best := v "候选数"
  let prior := get best x
  let change := if lower then below x prior else below prior x
  E.fold "当前数" "候选数" xs (.lit (.null intT))
    (.un .just (.cond change x prior))
def setSeq (xs : E) := E.un (.cast .seq) xs
def asSet (xs : E) := E.un (.cast .set) xs
def intersection (t : Ty) (xs ys : E) :=
  asSet (keep "成员" (setSeq xs) t (ys.has (v "成员")))
def difference (t : Ty) (xs ys : E) :=
  asSet (keep "成员" (setSeq xs) t (no (ys.has (v "成员"))))
def cartesian (t u : Ty) (xs ys : E) :=
  asSet (flat "左" (setSeq xs) (.pair t u)
    (collect "右" (setSeq ys) (.pair t u) ((v "左").pair (v "右"))))
def powerset (t : Ty) (xs : E) :=
  let ps := v "子集族"
  let more := collect "子集" ps (.many .set t) ((v "子集").cat (.one .set (v "元素")))
  asSet (.fold "元素" "子集族" (setSeq xs) (.one .seq (.empty .set t)) (ps.cat more))
def binding (t : Ty) (xs a : E) :=
  E.fold "映射项" "结果" (setSeq xs) (.lit (.null t)) (.cond ((v "映射项").first.eq a)
    (.un .just (v "映射项").second) (v "结果"))
def update (t u : Ty) (xs a b : E) :=
  (asSet (keep "映射项" (setSeq xs) (.pair t u) (neg (v "映射项").first a))).cat (.one .set (a.pair b))
def keys (t : Ty) (xs : E) := asSet (collect "映射项" (setSeq xs) t (v "映射项").first)
def values (u : Ty) (xs : E) := asSet (collect "映射项" (setSeq xs) u (v "映射项").second)
def formulas : Library :=
  let x := (v "对").first
  let y := (v "对").second
  let op := fun k body => Formula.mk k "对" (.pair intT intT) intT body
  [op "F7.加" (plus x y),op "F7.减" (minus x y),op "F7.乘" (times x y),
   ⟨"F7.序","对",.pair intT intT,.bit,below x y⟩,
   ⟨"F7.商余","对",.pair intT .nat,.opt (.pair intT .nat),divMod x y⟩,
   ⟨"F7.区间","对",.pair intT intT,seqT intT,interval x y⟩,
   ⟨"F7.最小","列",seqT intT,.opt intT,extreme true (v "列")⟩,
   ⟨"F7.最大","列",seqT intT,.opt intT,extreme false (v "列")⟩]
end Rule.Basis

