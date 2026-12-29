import Protagonist.SlotSupport

namespace SlotReview
open Joint Joint.Support Joint.SlotRelation Rule Lean

def net (q : Query) :=
  networkFormula ((q.seed.board.map Prod.fst ++ ["神灵","转校生"]).eraseDups) (gainsOf q)

def SupportedAtom (q : Query) (a : Atom) :=
  ∃ v : Domain, a ∈ v ∧ v ⊆ (net q).1.domain ∧ ∀ r ∈ (net q).2, Models v r

theorem atom_iff (q : Query) (a : Atom) :
    a ∈ (inference q).domain ↔ SupportedAtom q a := by
  have eq : inference q = propagate (net q).2 (net q).1 := inference_eq q
  constructor
  · intro ha
    have ok : ∀ r ∈ (net q).2, Models (inference q).domain r := by
      unfold net
      rw [← network_eq]
      exact inference_stable q
    exact ⟨_,ha,(propagate_iff ok (net q).1).mp (by rw [← eq]; exact List.Subset.refl _),ok⟩
  · rintro ⟨v,h,sub,ok⟩
    rw [eq]
    exact (propagate_iff ok (net q).1).mpr sub h

theorem exact_support (q : Query) {r : Row} {g : Input} {xs : List Slot}
    {ps : List (String × Slot)} (valid : Casting.Valid r)
    (load : Formal.load r (restrictSlots q) = .ok (g,xs))
    (values : Formal.values r = .ok ps) :
    g.exactTest xs = true ↔
      (gainsOf q).isEmpty = false → g.p.y = "FS.R3" → g.p.x = ["FS.R6"] →
      ∀ z ∈ ps, z.2.front = master → SupportedAtom q (master,z.1) := by
  simp only [Joint.SlotSupport.master_iff q valid load values, atom_iff]

#print axioms atom_iff
#print axioms exact_support

def ensure (b : Bool) (why : String) : IO Unit := do
  unless b do throw (IO.userError why)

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
  for (l,k) in ls.zipIdx do
    match Rule.Protocol.takeStep Round.program s l with
    | .ok t => s := t
    | .error e => throw (IO.userError s!"{name} 步{k+1} {e}")
  for a in ["0","1","2","joint"] do
    let auth := a == "joint"
    let v ← IO.ofExcept (Rule.Protocol.groupedView Round.program s cfg a auth s.log.length)
    let vs ← IO.ofExcept (v.getObjValAs? (List Json) "views")
    let cols := (vs.zip ["0","1","2"]).map fun (col,i) => col.setObjVal! "seat" (.str i)
    let wire := ((v.setObjVal! "audience" (.str a)).setObjVal! "authorized" (toJson auth))
      |>.setObjVal! "views" (toJson (if auth then cols else vs))
    let .accepted q ← IO.ofExcept (intake wire) | throw (IO.userError name)
    ensure (q.agrees cfg s && exactView q.target s) "投影不等"
    let (g,xs) ← IO.ofExcept (fromRaw w (restrictSlots q))
    ensure (g.p.y == "FS.R3" && g.p.x == ["FS.R6"] && g.exactTest xs) s!"槽失败 {name} {a}"
    let gs := gainsOf q
    let ms := ((g.sorted.map Prod.fst).zip xs).filterMap fun (n,x) =>
      if x.front == master then some n else none
    ensure (ms.length == 1 && gs.length == (if name == "alternate" then 0 else
      if delayed || name == "spent" then 1 else 2)) s!"守卫 {name} {toJson gs}"
    if delayed then ensure (ms == [name] && !(q.seed.board.map Prod.fst).contains name) "延迟主谋"
    for m in ms do
      let misses := (gs.filter fun t => !t.here.contains m).map Gain.cycle
      ensure (misses == misses.eraseDups &&
        (gs.isEmpty || (inference q).domain.contains (master,m))) "无支持"
    if auth then IO.println s!"{name} {ls.length} {ms} {toJson gs}"

def synthetic : IO Unit := do
  let p := ["甲","乙"]
  let g := Gain.mk "1" "学校" ["乙"]
  let empty := {g with here := []}
  for (gs,want) in [([g,g],p),([g,empty],["乙"]),([empty,empty],[]),
      ([empty,{empty with cycle := "2"}],p)] do
    let (b,rs) := network p gs
    let d := (propagate rs b).domain
    ensure ((p.filter fun a => d.contains (master,a)) == want) "配额"
    if want.isEmpty then ensure d.isEmpty "空域"
  let old : Seen := {phase := "5",live := [("甲","学校")]}
  let t := consume old ("盘面",["阶段","=","6",";","角色","甲","=","都市","死",";",
    "实物","学校","密","=","1",";"])
  ensure (t.live.isEmpty && t.phase == "6" && t.gains.head?.map Gain.here == some ["甲"]) "冻结"
  for shrink in [false,true] do
    let f := Matching.assignments [[],[0]] [0,1] shrink
    ensure ((List.range f.size).all (fun i => (f.get i).isNone)) "空域匹配"
    ensure (f.size == (if shrink then 0 else 2)) "空域地址"

#eval synthetic
#eval ["same","spent","cross","miss","alternate","神灵","转校生"].forM replayCase
end SlotReview


