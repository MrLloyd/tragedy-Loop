import Rules.Basis
open Rule Rule.Basis
def asV (i : Int) : V := .pair (.n i.toNat) (.n (-i).toNat)
def verifyExpr (term : E) (expected : V) : IO Unit := do
  let t ← IO.ofExcept (infer [] 0 formulas [] "F7" term)
  let got ← IO.ofExcept (eval formulas ⟨[],[],[],[]⟩ [] term)
  unless t == expected.ty && got == expected && got.valid do
    throw (IO.userError s!"{repr got} ≠ {repr expected}")
def testInt (x y : Int) : IO Unit := do
  let run := fun k => E.call k (.lit (.pair (asV x) (asV y)))
  verifyExpr (run "F7.加") (asV (x+y))
  verifyExpr (run "F7.减") (asV (x-y))
  verifyExpr (run "F7.乘") (asV (x*y))
  verifyExpr (run "F7.序") (.b (decide (x ≤ y)))
  let d := y.natAbs
  let term := E.call "F7.商余" (.lit (.pair (asV x) (.n d)))
  verifyExpr term (if d == 0 then .null (.pair intT .nat) else .just (.pair (asV (x/d)) (.n (x%d).toNat)))
def main : IO Unit := do
  IO.ofExcept (Book.audit ⟨[],0,formulas⟩)
  let numbers : List Int := [-(2^128),-13,-4,-1,0,1,3,9,2^80]
  for x in numbers do
    for y in numbers do testInt x y
  let range := fun i j => E.call "F7.区间" (.lit (.pair (asV i) (asV j)))
  verifyExpr (range (-2) 1) (.many .seq intT ([-2,-1,0,1].map asV))
  verifyExpr (range 2 (-1)) (.many .seq intT [])
  verifyExpr (.call "F7.最小" (range 2 (-1))) (.null intT)
  verifyExpr (.call "F7.最大" (range (-1) 2)) (.just (asV 2))
  let set := fun (xs : List Nat) => V.pack .set .nat (xs.map V.n)
  let x := E.lit (set [1,2])
  let y := E.lit (set [2,3])
  verifyExpr (intersection .nat x y) (set [2])
  verifyExpr (difference .nat x y) (set [1])
  verifyExpr (powerset .nat x) (.pack .set (.many .set .nat) ([[],[1],[2],[1,2]].map set))
  verifyExpr (cartesian .nat .nat x y).size (.n 4)
  let map0 := update .nat .nat (.empty .set (.pair .nat .nat)) (.n 2) (.n 8)
  let map1 := update .nat .nat map0 (.n 2) (.n 0)
  verifyExpr (binding .nat map1 (.n 2)) (.just (.n 0))
  verifyExpr (binding .nat map1 (.n 3)) (.null .nat)
  verifyExpr (keys .nat map1) (set [2])
  verifyExpr (values .nat map1) (set [0])
  IO.println "F7 有符号加减乘、比较与正除商余 81 组，闭区间、极值、集合、部分映射通过。"

