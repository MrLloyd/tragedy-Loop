import Rules.Fixed
open Rule Rule.Machine

def sites (xs : List String) := V.many .seq Deal.placeT (xs.map (V.key "位置"))
def siteCase (z dest : String) : IO Unit := do
  let loc := V.many .seq Deal.locT [.pair (.key "卡" "医生") (.key "区域" z)]
  let old := sites ["库存","医生","医院","医生"]
  let during := sites ["库存","医生","护士","医生"]
  let r : Row := [("loc",loc),("oldSites",old),("attached",during)]
  let .ok result := eval Round.program.library ⟨r,r,[],[]⟩ [] (Casting.expr "HSA.取下")
    | throw (IO.userError "取下求值失败")
  unless result == sites ["库存",dest,"护士",dest] do throw (IO.userError s!"{z} {repr result}")

def main : IO Unit := do
  for a in Deal.boardNames do siteCase a a
  siteCase "远方" "库存"
  siteCase "移除" "库存"
  let .ok (.arr cs) := Lean.Json.parse (← IO.FS.readFile "tests/configs.json")
    | throw (IO.userError "制作输入")
  let some hsa := cs[5]? | throw (IO.userError "HSA 配置")
  let .ok (.arr players) := hsa.getObjVal? "roster" | throw (IO.userError "名单")
  let .ok part := Lean.Json.parse
    "{\"name\":\"临时工\",\"role\":{\"front\":\"平民\",\"back\":null},\"origin\":\"都市\",\"sources\":[]}"
    | throw (IO.userError "附加卡")
  let hsaWorker := hsa.setObjVal! "roster" (.arr (players.push part))
  for cfg in cs.push hsaWorker do
    let .ok r := Casting.parse cfg | throw (IO.userError "制作校验")
    let .ok initial := Flow.beginGame Round.program Round.extra cfg | throw (IO.userError "开局")
    for k in Casting.layout.map Prod.fst do
      unless initial.now.lookup k == r.lookup k do throw (IO.userError k)
    let .ok (.many _ _ qs) := eval Round.program.library (snapshot initial) [] (Casting.expr "G9.题键")
      | throw (IO.userError "题键求值")
    let names := Invariant.names initial.now
    unless qs.all (fun a => names.contains (Invariant.key a)) &&
      names.all (fun a => (qs.map Invariant.key).contains a) && !names.contains (.key "卡" "临时工？") do
      throw (IO.userError "制作范围")
    if cfg == hsaWorker then
      unless (qs.map Invariant.key).count (.key "卡" "临时工") == 1 do
        throw (IO.userError "临时工数量")
  IO.println s!"{cs.size} 配置首行、题键及 HSA 6 个取下去向通过"
#print axioms Rule.Invariant.reachable_layout
#print axioms Rule.Invariant.decision_switch
