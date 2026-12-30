import Quota

namespace Quota
open Joint Joint.Support Joint.SlotRelation Rule Lean

def ensure (b : Bool) (why : String) : IO Unit := do
  unless b do throw (IO.userError why)


def clock (s : Machine.State) : IO Nat := do
  let some (.n n) := s.now.lookup "loop" | throw (IO.userError "缺轮号")
  return n

def inspect (cfg : Json) (s : Machine.State) (x : String) (a : String) : IO Nat := do
    let auth := a == "joint"
    let v ← IO.ofExcept (Rule.Protocol.groupedView Round.program s cfg a auth s.log.length)
    let vs ← IO.ofExcept (v.getObjValAs? (List Json) "views")
    let cols := (vs.zip ["0","1","2"]).map fun (col,i) => col.setObjVal! "seat" (.str i)
    let wire := ((v.setObjVal! "audience" (.str a)).setObjVal! "authorized" (toJson auth))
      |>.setObjVal! "views" (toJson (if auth then cols else vs))
    let result ← IO.ofExcept (intake wire)
    let .accepted q := result | do
      let .outside := result | throw (IO.userError "冲突")
      return 0
    ensure (q.agrees cfg s && exactView q.target s) "投影"
    let (g,xs) ← IO.ofExcept (fromRaw cfg.compress (restrictSlots q))
    ensure (g.p.y == "FS.R3" && g.p.x == ["FS.R6"] && g.exactTest xs) "原配"
    let gs := gainsOf q
    let cs := misses x gs
    ensure (cs == cs.eraseDups) "超额"
    unless gs.isEmpty do
      ensure ((people q).contains x && (inference q).domain.contains (master,x)) "误删"
      for (gain,i) in gs.zipIdx do
        ensure (assign x gs (originVar i) == (if gain.here.contains x then "同区" else "流言")) "来源"
    return 1

def replayCase (name : String) : IO Unit := do
  let delayed := ["神灵","转校生"].contains name
  let source := if delayed then "cross" else name
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"audit/joint/fixtures/{source}.json"))
  let c ← IO.ofExcept (j.getObjVal? "config")
  let ls ← IO.ofExcept (j.getObjValAs? (List Json) "labels")
  let c ← if delayed then do
    let rs ← IO.ofExcept (c.getObjValAs? (Array Json) "roster")
    let god := name == "神灵"
    let changed := (rs[3]!.setObjVal! "name" (.str name)).setObjVal! "origin"
      (.str (if god then "神社" else "学校"))
    pure ((c.setObjVal! "roster" (.arr (rs.set! 3 changed))).setObjVal! "extra"
      (Json.mkObj [(if god then "loop" else "day",toJson 2)]))
    else pure c
  let ls := if delayed then ls.take 37 else ls
  let w := c.compress
  let cfg ← IO.ofExcept (Json.parse w)
  let mut s ← IO.ofExcept (Flow.beginGame Round.program Round.extra cfg)

  let (g,xs) ← IO.ofExcept (fromRaw w allowAll)
  let [x] := ((g.sorted.map Prod.fst).zip xs).filterMap (fun (n,z) =>
    if z.front == master then some n else none) | throw (IO.userError "主谋数量")
  let seats := ["0","1","2","joint"]
  let mut accepted := 0
  let mut used := false
  let mut charges := 0
  for a in seats do
    accepted := accepted + (← inspect cfg s x a)
    ensure (clues (if a == "joint" then "0" else a) s).isEmpty "初始线索"
  for (l,k) in ls.zipIdx do
    let t ← IO.ofExcept (Rule.Protocol.takeStep Round.program s l)
    let n ← clock s
    let next ← clock t
    let ctx := s!"{name} 步{k+1} 轮{n} 主谋{x}"
    ensure (n ≤ next) ctx
    ensure (!used || booked s || waiting s) (ctx ++ "占用未保留")
    if charge s then
      ensure (!used && !booked s) (ctx ++ "重复提交")
      charges := charges + 1
    for a in seats do
      accepted := accepted + (← inspect cfg t x a)
      if a != "joint" && name != "alternate" then
        let old := clues a s
        let new := clues a t
        let delta := new.drop old.length
        ensure (toJson new == toJson (old ++ delta)) "序列"
        let cs := misses x delta
        ensure (cs.isEmpty || (charge s && cs == [toString n])) s!"{ctx} 来源 {cs} {repr s.pc}"
    used := n == next && (used || charge s)
    s := t
  let count := (clues "0" s).length
  if name != "alternate" then
    ensure (count == (if delayed || name == "spent" then 1 else 2)) "末点线索数"
  IO.println s!"{name} {x} 步 {ls.length} 受理 {accepted}/{4*(ls.length+1)} 提交 {charges} 原始线索 {count}"

#eval ["same","spent","cross","miss","alternate","神灵","转校生"].forM replayCase
end Quota
