import Protagonist.Observation

namespace Joint.Receipt

def kinds (xs : List Msg) :=
  (xs.map Prod.fst).filter (fun k => k == "盘面" || k == "选择")

def tick (a : Nat × List Nat) (k : String) : Nat × List Nat :=
  if k == "盘面" then (a.1+1,a.2) else (a.1,a.2 ++ [a.1])

def marks (xs : List Msg) := (kinds xs).foldl tick (0,[])

def indices (ns : List Nat) :=
  ns.zipIdx.flatMap fun (n,i) => List.replicate n i

def pairs (v : View) := (indices v.counts).zip (marks v.msgs).2

/-- 同一组共用盘面计数。组间只要求非降，保留没有盘差的连续选择。 -/
def keep (h : Target) : Bool :=
  if h.all (fun v => ["0","1","2"].contains v.seat) then
    let ps := h.flatMap pairs
    ps.all fun a => ps.all fun b => decide (a.1 ≤ b.1 → a.2 ≤ b.2)
  else true

end Joint.Receipt
