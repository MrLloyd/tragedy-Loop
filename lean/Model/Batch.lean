import Model.Algebra
namespace Forward

inductive Effect where
  | kill (a : String)
  | revive (a : String)
  | protagonist
  | failure
  | add (cell : Key)
  | remove (cell : Key)
  | transfer (src dst : Key)
  | meterUp
  | meterDown
  deriving DecidableEq, Repr

structure Request where
  src : String
  effect : Effect
  n : Nat := 1
  deriving DecidableEq, Repr

abbrev Bag := Effect → Nat

def bag (rs : List Request) : Bag :=
  fun e => (rs.map fun r => if r.effect == e then r.n else 0).sum

def hospital (c : Config) (b : Board) (source : String) (area := "医院")
    (virtual : List Key := []) : List Request :=
  let n := (effective c b area).p
  let hits := b.live.filter fun a => (virtual.lookup a).getD (b.position a) == area
  (if n >= 1 then hits.map (fun a => Request.mk source (.kill a) 1) else []) ++
    if n >= 2 then [⟨source,.protagonist,1⟩] else []

def intercepted (b : Board) (limits : Limits) (a : String) :=
  (b.protectedCards limits).contains a && b.position a == b.position "从者"

def mortalHits (c : Config) (b : Board) (a : String) (n : Nat) :=
  if b.living a && !(traits c b a).contains "不死" then n else 0

def hits (c : Config) (b : Board) (limits : Limits) (q : Bag) (a : String) :=
  let extra := if a != "从者" then 0 else
    ((b.live.filter (intercepted b limits)).map fun t =>
      mortalHits c b t (q (.kill t)) - b.count t "护").sum
  mortalHits c b a (q (.kill a) + extra)

def deaths (c : Config) (b : Board) (limits : Limits) (q : Bag) :=
  b.live.filter fun a => !intercepted b limits a && hits c b limits q a > b.count a "护"

def guardCost (c : Config) (b : Board) (limits : Limits) (q : Bag) (a : String) :=
  min (b.count a "护") (hits c b limits q a)

def available (c : Config) (b : Board) (limits : Limits) (q : Bag) (k : Key) :=
  b.count k.1 k.2 - (q (.remove k) + if k.2 == "护" then guardCost c b limits q k.1 else 0)

def sent (remaining demand : Nat) := min remaining demand

def boundCell (k : Key) (v : Nat) :=
  if boards.contains k.1 then if k.2 == "密" then min 3 v else 0
  else if k.2 == "护" then min 1 v else v

def balances (c : Config) (b : Board) (limits : Limits) (q : Bag) :
    Except String (List (Key × Nat)) := do
  let cells := (c.entities ++ boards).flatMap (fun a => kinds.map (a,·))
  let stock := available c b limits q
  let mut transfers : List (Key × Key × Nat) := []
  for k in cells do
    let targets := cells.filter (fun dst => q (.transfer k dst) > 0)
    if targets.length > 1 && (targets.map fun dst => q (.transfer k dst)).sum > stock k then
      throw ("转移资源冲突 " ++ k.1 ++ k.2)
    for dst in targets do
      transfers := (k,dst,sent (stock k) (q (.transfer k dst))) :: transfers
  let room := 1 - (c.entities.map (b.count · "护")).sum
  let result := cells.filterMap fun k =>
    let outgoing := ((transfers.filter (·.1 == k)).map (·.2.2)).sum
    let incoming := ((transfers.filter (·.2.1 == k)).map (·.2.2)).sum
    let extra := if k.2 == "护" then min room (q (.add k)) else q (.add k)
    let n := boundCell k (stock k - outgoing + incoming + extra)
    if n == 0 then none else some (k,n)
  if ((result.filter (·.1.2 == "护")).map Prod.snd).sum > 1 then throw "护卫冲突"
  return result

structure Commit where
  board : Board
  killed : List String
  demands : List String
  deriving Repr, DecidableEq

def meterAfter (b : Board) (q : Bag) :=
  b.meter.map (fun n => n + q .meterUp - q .meterDown)

def settle (c : Config) (b : Board) (limits : Limits) (q : Bag) : Except String Commit := do
  let changes ← balances c b limits q
  let killed := deaths c b limits q
  let dead := (b.dead.filter fun a => q (.revive a) == 0 || b.position a == "移除") ++ killed
  let meter := meterAfter b q
  let demands := (if q .protagonist > 0 && !limits.soldier then ["主人公死亡"] else []) ++
    (if q .failure > 0 then ["失败"] else [])
  return ⟨{b with tokens := changes, dead, meter},killed,demands⟩

def commit (c : Config) (b : Board) (limits : Limits) (requests : List Request) :=
  settle c b limits (bag requests)
end Forward
