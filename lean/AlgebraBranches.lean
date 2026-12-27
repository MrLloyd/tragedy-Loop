import Rules.Round
import Rules.Driver
import Rules.Invariant

/-! 只用于原 21 局逐点改选。始终保留完整前缀，检查只读新行和真实控制。 -/
open Lean Rule Rule.Machine Rule.Invariant

instance (vs : List V) : Decidable (uniqueKeys vs) := by unfold uniqueKeys; infer_instance

def checkStock (r : Row) : Bool :=
  decide (uniqueKeys (items r "tokens")) && guards r ≤ 1 &&
  (items r "tokens").all fun
    | .pair (.pair a (.key "种类" k)) (.n n) =>
      ["友","不安","密","护","希","绝"].contains k && 0 < n &&
      ((entityPlaces r).contains a || (boards.contains a && k == "密" && n ≤ 3))
    | _ => false

def checkPlace (r : Row) : Bool :=
  let loc := items r "loc"
  let ds := items r "dead"
  let roles := items r "roleMap"
  decide (uniqueKeys loc) && decide ds.Nodup && ds.all (located r).contains &&
  decide (uniqueKeys roles) && (entities r).all (roles.map key).contains &&
  loc.all fun
    | .pair a (.key "区域" z) => (entities r).contains a && ("远方"::"移除"::Deal.boardNames).contains z
    | _ => false

def cardOk (r : Row) (a : V) : Bool := Id.run do
  let .pair i (.pair (.key "牌" k) (.n n)) := key a | return false
  let .many _ _ rows := Constants.actions | return false
  let side := if i == V.key "席" "J" then "J" else "H"
  unless n > 0 && Invariant.seats.contains i && rows.any (fun
    | .pair (.key "阵营" s) (.pair (.key "牌" name)
        (.pair (.n limit) (.pair (.b _) (.key "牌组" group)))) =>
      s == side && name == k && (group == "授予" || n ≤ limit) &&
        (group != "AHR" || r.lookup "m" == some (.key "模组" "AHR"))
    | _ => false) do return false
  match val a with
  | .pair (.key "牌区" z) (.null t) => return t == Deal.placeT && ["手中","库存","已用","除外"].contains z
  | .pair (.key "牌区" z) (.just target) =>
    return ["暗置","明置"].contains z && (items r "placedAt").any fun
      | .pair u (.many .seq t xs) => u == key a && t == Deal.placeT && xs.contains target
      | _ => false
  | _ => return false

def checkDeal (r : Row) : Bool :=
  decide (uniqueKeys (items r "zones")) && decide (uniqueKeys (items r "placedAt")) &&
  Invariant.seats.all (fun i => decide (occupied i r).Nodup) && (items r "zones").all (cardOk r)

def checkControl (r : Row) (pc : Control.Cursor) : Bool :=
  let done := r.lookup "phase" == some (.key "文本" "终局")
  match pc with
  | .finish w ws => done && ((items r "winners").isEmpty || items r "winners" == (w::ws).map (V.key "席"))
  | .live first tail => !done && (first::tail).all fun work =>
    (frames work).all (fun f => Round.program.nodes.any (·.key == f.address))

def checkStage (r : Row) : Bool :=
  (items r "eventTracks").all fun
    | .many .seq t xs => t == Rule.Event.stageT && xs.all fun
      | .pair (.key "事件" k) (.n i) => (k == "" && i == 0) ||
        Rule.Event.catalogue.any (fun (name,_,n) => name == k && i < n)
      | _ => false
    | _ => false

def checkAt (r : Row) (pc : Control.Cursor) (n : Nat) : IO Unit := do
  let pos := s!"{n} {Driver.cursor pc}"
  unless Round.program.schema.all (fun f => (r.lookup f.name).any fun v => v.valid && v.ty == f.ty) do
    throw (IO.userError (pos ++ " 类型"))
  unless checkPlace r do throw (IO.userError s!"{pos} 位置 {items r "loc" |>.map Protocol.render}")
  unless checkStock r do throw (IO.userError s!"{pos} 实物 {items r "tokens" |>.map Protocol.render}")
  unless checkDeal r do throw (IO.userError s!"{pos} 行动牌 {(items r "zones").filter (!cardOk r ·) |>.map Protocol.render}")
  unless checkStage r do throw (IO.userError s!"{pos} 段号")
  unless checkControl r pc do throw (IO.userError s!"{pos} 控制")
  unless nat r "eventStart" ≤ n-1 && decide (items r "used").Nodup do throw (IO.userError s!"{pos} 来源")
  unless 1 ≤ nat r "loop" && nat r "loop" ≤ nat r "loops" && nat r "day" ≤ nat r "days" do
    throw (IO.userError s!"{pos} 时序")
  let letters := items r "letters"
  unless letters.isEmpty || (r.lookup "m" == some (.key "模组" "LL") && letters.length == 3 &&
    ["A","B","C"].all fun k => letters.contains (.key "文本" k)) do throw (IO.userError s!"{pos} 字母")

def alternatives (s : Machine.State) (taken : Label) : IO (Nat × Nat) := do
  let .ok (some inst) := normalize Round.program s | throw (IO.userError "合法前缀未生成指令")
  let candidates := match inst.dom with
    | .cross (.choose ..) (.inject ..) =>
      let size := inst.dom.card
      ([0,size/2,size-1].flatMap (fun i => inst.page i 1)).eraseDups
    | _ => inst.labels
  let mut count := 0
  let mut edges := 0
  for label in candidates do
    if label == taken then continue
    let .ok w := Protocol.wireOf inst label | throw (IO.userError "无法编码")
    let .ok l := Protocol.parseLabel inst (toJson w) | throw (IO.userError "无法解码")
    unless l == label do throw (IO.userError "标签不保真")
    let r ← match Space.Cost.expand Round.program s [l] with
      | .ok r => pure r
      | .error (index,msg) =>
        throw (IO.userError s!"从 {s.log.length} 步改选 {toJson w} 在 {index} 步失败 {msg}")
    let es := r.state.log.drop s.log.length
    for entry in es, i in [:es.length] do
      try checkAt entry.after entry.next (s.log.length+i+1)
      catch e => throw (IO.userError s!"从 {s.log.length} 步改选 {toJson w} {e}")
    count := count+1
    edges := edges+es.length
  return (count,edges)

def runCase (row : Json) (probe : Bool) : IO Unit := do
  let .ok cfg := row.getObjVal? "config" | throw (IO.userError "制作")
  let .ok title := row.getObjVal? "case" | throw (IO.userError "案例名")
  let .ok ls := row.getObjValAs? (List Json) "inputs" | throw (IO.userError "标签")
  let .ok start := Flow.beginGame Round.program Round.extra cfg | throw (IO.userError "初始化")
  let .ok last := Driver.run Round.program ⟨cfg,start,#[]⟩ ls true | throw (IO.userError "重放")
  unless (outcome last.state).isSome do throw (IO.userError "未终局")
  checkAt start.now start.pc 0
  let mut s := start
  let mut branches := 0
  let mut edges := 0
  for e in last.state.log do
    if probe && e.label.mode != .auto then
      let (count,steps) ← alternatives s e.label
      branches := branches+count
      edges := edges+steps
    checkAt e.after e.next (s.log.length+1)
    s := record s e.label e.messages e.after e.next
  IO.println (Json.mkObj [("case",title),("steps",toJson s.log.length),("branches",toJson branches),("extra",toJson edges)]).compress

def main (args : List String) : IO Unit := do
  let .ok raw := Json.parse (← IO.FS.readFile "audit/isolated.json") | throw (IO.userError "输入")
  let .ok (.arr cases) := raw.getObjVal? "cases" | throw (IO.userError "案例")
  let indices := args.filterMap String.toNat?
  for row in cases, i in [:cases.size] do
    if indices.isEmpty || indices.contains i then
      try runCase row (args.contains "alternatives")
      catch e => throw (IO.userError s!"案例 {i} {e}")

