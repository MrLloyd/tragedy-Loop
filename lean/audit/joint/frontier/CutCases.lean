import Protagonist.FrontierCut

/-! 仅验收。按原始标签取合法路径，按实际发布的长度向量检验最新共同位置。
用节点和阶段标记验收行，绝不把私有控制点传给切点函数。 -/
open Lean Joint Rule Machine

namespace Audit.Cuts

def check (ok : Bool) (s : String) : IO Unit :=
  unless ok do throw (IO.userError s)

def snapshot (s : State) (ids : Seats) : Target :=
  let g := Rule.Protocol.choiceGroups ids s.log
  ids.zipIdx.map fun (i,k) =>
    ⟨i,((observe s i s.log.length).getD []).map canon,g.map fun row => row[k]?.getD 0⟩

/-- 只在由实际前缀取到的目标或其已核前缀上用长度交集判据。
    不调 exactView、visible、groupsOf，也不取阶段标签判共同。 -/
def positions (h : Target) (s : State) : List Nat := Id.run do
  let mut counts := h.map (fun _ => 0)
  let mut ng := 0
  let mut out : List Nat := []
  let sizes := h.map fun v => v.msgs.length
  let goal := (h.head?.map fun v => v.counts.length).getD 0
  if counts == sizes && ng == goal then out := [0]
  for (e,j) in s.log.zipIdx do
    let columns := h.map fun v => e.messages.filter fun m => m.audience.contains v.seat
    counts := counts.zipWith (· + ·) (columns.map List.length)
    if columns.any fun c => c.any (·.kind == "选择") then ng := ng + 1
    if counts == sizes && ng == goal then out := (j+1)::out
  return out

def phase (s : State) : String :=
  match s.now.lookup "phase" with
  | some (.key _ x) => x
  | _ => ""

def boundary (s : State) (point : Nat) (t : State) (happened : Bool) : String := Id.run do
  let was := phase s
  let now := phase t
  let ms := (t.log.getLast?.map Event.messages).getD []
  if point == 6 then return "R"
  if point == 22 then return "M"
  if point == 301 then return "J7"
  if was == "6" && now == "6" then
    if ms.any (·.kind == "拒绝") then return "D"
  if was == now then return ""
  match now with
  | "1" => return if was == "9" then "N" else "L"
  | "2" => return "P"
  | "3" => return "A"
  | "5" => return "K"
  | "6" => return "F"
  | "7" => return "E"
  | "8" => return if happened then "V" else ""
  | "轮末" => return "W"
  | "商议" => return if was == "轮末" then "C" else ""
  | "复原" => return "R0"
  | "决战准备" | "C推理" | "终局" => return "T"
  | _ => return ""

def groups : List Seats := [["0"],["1"],["2"],["0","1","2"]]

def verify (name a b : String) (p t : State) : IO Unit := do
  let mut result : Array Json := #[]
  for ids in groups do
    let old := snapshot p ids
    let target := snapshot t ids
    let cuts := positions old t
    let some pos := cuts.head? | throw (IO.userError "前缀缺整步")
    let chosen := FrontierCut.choose [(2,old),(1,snapshot {p with log := []} ids)] t
    check (chosen == some (2,pos)) s!"{name} {a}→{b} {ids} {chosen} != {pos}"
    check (FrontierCut.choose [(3,target),(2,old)] t == some (3,t.log.length)) "同目标"
    let n := old.map fun v => v.msgs.length
    let g := (old.head?.map fun v => v.counts.length).getD 0
    result := result.push (.arr #[toJson n,toJson g,toJson cuts,toJson chosen])
  IO.println (Json.arr #[toJson name,toJson a,toJson b,toJson p.log.length,
    toJson t.log.length,.arr result]).compress

def rejected (prev h t : State) : IO Unit := do
  let ids := ["0","1","2"]
  let broken := (snapshot h ids).take 1 ++ (snapshot prev ids).drop 1
  let fixed := snapshot prev ids
  check (positions broken t == []) "三席反例未跳过"
  check (FrontierCut.choose [(2,broken),(1,fixed)] t ==
    ((positions fixed t).head?.map (1,·))) "三席误认"
  check (FrontierCut.choose [(2,broken)] t == none) "三席未回根"
  IO.println (Json.arr #[toJson "三席错位", toJson prev.log.length, toJson h.log.length,
    toJson t.log.length]).compress

def run (name : String) (cfg : Json) (xs : List Json) : IO (Option (State × State × State)) := do
  let mut s ← IO.ofExcept (Flow.beginGame Round.program Round.extra cfg)
  let mut inputs := xs
  let mut prev := s
  let mut old := ""
  let mut a := s
  let mut first := s
  let mut happened := false
  let mut occ : Option (State × State × State) := none
  for _ in [:600] do
    let some n ← IO.ofExcept (normalize Round.program s) | throw (IO.userError "提前结束")
    let item ← if n.mode == .auto then pure (Json.str "auto") else do
      let some next := inputs.head? | throw (IO.userError s!"{name} 选择不足 {n.node.key}")
      pure next
    if n.mode != .auto then inputs := inputs.drop 1
    let l ← IO.ofExcept (Rule.Protocol.parseLabel n item)
    let t ← IO.ofExcept ((step Round.program s l).mapError (fun why => s!"{name} {s.log.length} {why}"))
    let tag := boundary s n.node.point t happened
    if n.node.point == 301 then
      happened := (t.log.getLast?.map Event.messages).getD [] |>.any fun m =>
        m.kind == "事件" && m.args.contains "发生"
      if happened then occ := some (prev,t,t)
    if tag == "E" then happened := false
    if old == "A" && n.node.key == "放置0" then first := t
    if tag != "" && (old != "" || tag == "R") then
      if old != "" then verify name old tag prev t
      if name == "WM-重复拒绝" && old == "D" && tag == "D" then return none
      if tag == "A" then a := t
      if tag == "K" then
        verify name "A" tag a t
        if name == "FS-0" then rejected a first t
      prev := t
      old := tag
    if tag == "V" then occ := occ.map fun (e,h,_) => (e,h,t)
    if tag == "T" then return occ
    s := t
  throw (IO.userError "外部验收上界")

def silver (fixture : Json) : IO Unit := do
  let cfg ← IO.ofExcept (fixture.getObjVal? "config")
  let labels ← IO.ofExcept (fixture.getObjValAs? (List Json) "inputs")
  let event ← IO.ofExcept (cfg.getObjValAs? (List Json) "calendar")
  let cat := cfg.setObjVal! "calendar" (toJson
    (event.map fun e => e.setObjVal! "actor" (.str "黑猫")))
  let some (e,h,_) ← run "银弹-小女孩" cfg labels | throw (IO.userError "小女孩未发生")
  let some (ec,hc,k) ← run "银弹-黑猫" cat labels | throw (IO.userError "黑猫未发生")
  check (hc.log.length < k.log.length) "黑猫未至 V"
  for ids in groups do
    let old := snapshot h ids
    let prev := snapshot e ids
    check (decide (prev = snapshot ec ids)) "判定前不一致"
    check (fits (snapshot k ids) h && positions old k == []) "判定未跳过"
    let expected := (positions prev k).head?.map (1,·)
    let actual := FrontierCut.choose [(2,old),(1,prev)] k
    check (expected.isSome && actual == expected && FrontierCut.choose [(2,old)] k == none)
      "错误继承银弹判定"
    IO.println (Json.arr #[toJson "银弹跨边",toJson ids,toJson (positions old k),
      toJson (positions prev k),toJson actual]).compress

end Audit.Cuts

def main (args : List String) : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "audit/isolated.json"))
  let xs ← IO.ofExcept (j.getObjValAs? (List Json) "cases")
  for (row,i) in xs.zipIdx do
    if args.isEmpty || args.contains (toString i) then
      let cfg ← IO.ofExcept (row.getObjVal? "config")
      let mod ← IO.ofExcept (cfg.getObjValAs? String "m")
      let ls ← IO.ofExcept (row.getObjValAs? (List Json) "inputs")
      discard <| Audit.Cuts.run s!"{mod}-{i}" cfg ls
      if i == 12 then
        discard <| Audit.Cuts.run "WM-重复拒绝" cfg (ls.take 9 ++ ls.drop 8)
  if args.isEmpty || args.contains "silver" then
    let f ← IO.ofExcept (Json.parse (← IO.FS.readFile "audit/joint/frontier/silver.json"))
    Audit.Cuts.silver f
