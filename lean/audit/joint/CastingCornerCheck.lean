import Protagonist.Canonical
import Protagonist.Input

open Joint Lean
namespace Audit.Corners

def check (ok : Bool) (description : String) : IO Unit := do
  unless ok do throw <| IO.userError description

def legal (c : Json) : IO Unit := do
  if let .error e := Rule.Casting.parse c then
    throw <| IO.userError s!"F2 拒绝 {e}\n{c.compress}"

def take (f : Family Json) (i : Nat) : IO Json := do
  check (i < f.size) s!"越界 {i}"
  let some c := f.get i | throw <| IO.userError s!"空地址 {i}"
  legal c
  return c

def roots (j : Json) : List String :=
  match j with
  | .obj xs => showTree xs
  | _ => []
where
  showTree : RBNode String (fun _ => Json) → List String
    | .leaf => ["∅"]
    | .node c l k _ r =>
      let mark := match c with | .black => "B" | .red => "R"
      (mark ++ k) :: (showTree l ++ showTree r)

def rows (c : Json) (k : String) := Key.items (Key.fld c k)
def shapes (j : Json) := [roots j,roots (Key.fld j "extra")] ++
  (rows j "calendar").map roots ++
  (rows j "roster").flatMap (fun c => [roots c,roots (Key.fld c "role")])

/-- 重建构造器的插入顺序供解析，也可反转全部对象的字段顺序。 -/
def wire (j : Json) (backward : Bool) : String :=
  let obj := fun ps : List (String × String) =>
    let ps := if backward then ps.reverse else ps
    "{" ++ String.intercalate "," (ps.map fun (k,v) => (Json.str k).compress ++ ":" ++ v) ++ "}"
  let arr := fun ss : List String => "[" ++ String.intercalate "," ss ++ "]"
  let vals := fun c ks => (ks : List String).map fun k => (k,(Key.fld c k).compress)
  let cast := (rows j "roster").map fun c =>
    let r := Key.fld c "role"
    let s := if r.isNull then "null" else obj (vals r ["front","back"])
    obj (vals c ["name"] ++ [("role",s)] ++ vals c ["origin","sources"])
  let dates := (rows j "calendar").map fun d =>
    obj (vals d ["day","title","note","event","actor","secret"])
  let head := ["m","seats","talk","special","loops","days","title","y","x"] ++
    (if (j.getObjVal? "d").isOk then ["d"] else [])
  let extra := obj (vals (Key.fld j "extra") ["b","t","added","copy","territory","limit","loop","day","y2"])
  obj (vals j head ++ [("calendar",arr dates),("roster",arr cast),("extra",extra)])

def verifyWire (c : Json) : IO Unit := do
  let parsed ← IO.ofExcept (Json.parse (wire c false))
  check (parsed == c && shapes parsed == shapes c) "按构造次序的线文未还原树形"
  let reversed ← IO.ofExcept (Json.parse (wire c true))
  check (reversed == c && shapes reversed != shapes c) "未覆盖同记录异树形"
  let privateStr := Json.str "秘密;\x00\nπ😀"
  let dates := (rows reversed "calendar").map fun d => d.setObjVal! "secret" privateStr
  let tr := (reversed.setObjVal! "title" privateStr).setObjVal! "calendar" (toJson dates)
  legal tr
  let out := eraseText tr
  check (out == c && shapes out == shapes c && gameKey tr == gameKey c)
    "归空的键、字段或树形不一致"
  let reverseList := fun k => c.setObjVal! k (toJson (rows c k).reverse)
  check (gameKey (reverseList "roster") == gameKey c && gameKey (reverseList "calendar") == gameKey c)
    "名单或日历换序改变键"
  if (rows c "x").length == 2 then
    check (gameKey (reverseList "x") != gameKey c) "丢失副线顺序"

def s0 : Seed := ⟨"FS",0,2,2,some 1,[(1,"失踪","公开;\x00\nπ😀")],
  [("医生","医院"),("职员","都市"),("男学生","学校"),("女学生","学校")]⟩

def branch (s : Seed) (p : Structure) (idx : Nat := 0) : IO (Family Json) := do
  let some r := (Make.delayed s)[idx]? | throw <| IO.userError "没有对应名单"
  return Make.branch s r p 2 allowAll

def atDay (c : Json) (idx : Nat := 0) : Json := (rows c "calendar")[idx]?.getD .null

def pastArrival (c : Json) (arrived : Bool) : IO Query := do
  let fixture ← IO.ofExcept (Json.parse (← IO.FS.readFile "audit/joint/fixtures/same.json"))
  let labels ← IO.ofExcept (fixture.getObjValAs? (List Json) "labels")
  let mut s ← IO.ofExcept (Rule.Flow.beginGame Rule.Round.program Rule.Round.extra c)
  for l in labels.take 10 do
    s ← IO.ofExcept (Rule.Protocol.takeStep Rule.Round.program s l)
  let view ← IO.ofExcept (Rule.Protocol.view Rule.Round.program s c "0" s.log.length)
  let req := Json.mkObj [("audience",.str "0"),("views",toJson [view])]
  let .accepted q ← IO.ofExcept (intake req) | throw <| IO.userError "候场查询未受理"
  let announced := (visible s "0").any fun m =>
    m.1 == "盘面" && (panelRows m.2).contains ["角色","转校生","=","学校","活"]
  check (announced == arrived && !((q.seed.board.map Prod.fst).contains "转校生") &&
    !((q.seed.board.map Prod.fst).contains "神灵") && q.seed.board.length == 2)
    "候场状态或首轮初见提取错误"
  return q

def checkFs : IO Unit := do
  let fs ← IO.ofExcept (Make.loadSlots "FS" {y := "FS.R3",x := ["FS.R6"]})
  let reg ← branch s0 fs
  let a ← take reg 0
  let b ← take reg 24
  let z ← take reg (24*4)
  check (Key.fld (atDay a) "actor" != Key.fld (atDay b) "actor" && gameKey a != gameKey b)
    "当事人坐标被书写排列阻塞"
  check (a != z && gameKey a == gameKey z) "省写来源不能改变键"
  let altered := (atDay a).setObjVal! "note" (Json.str "公开;π")
  check (gameKey a != gameKey (a.setObjVal! "calendar" (toJson [altered]))) "公开说明丢失"
  verifyWire a
  let hidden := {s0 with board := s0.board.take 2}
  let impossible ← branch hidden fs
  check (impossible.size == 0) "缺少身份槽"
  let late ← branch hidden fs 3
  let after ← take late (24*3)
  let after2 ← take late (24*3 + 24*4)
  check (Key.fld (atDay after) "actor" == .str "转校生" &&
    Key.fld (Key.fld after "extra") "loop" == toJson 2 &&
    Key.fld (Key.fld after2 "extra") "day" == toJson 2) "候场当事人未保留"
  let one ← pastArrival after true
  let two ← pastArrival after2 false
  check (one.seed == two.seed && one.target != two.target) "应到场时才区分两个版本"
  let second := {s0 with board := [("仙人","神社")] ++ s0.board.tail}
  let hermit ← branch second fs
  let lo ← take hermit 0
  let hi ← take hermit (24*4*2)
  check (Key.fld (Key.fld lo "extra") "limit" == toJson 0 &&
    Key.fld (Key.fld hi "extra") "limit" == toJson 2 && gameKey lo != gameKey hi) "仙人上界或键错误"
  IO.println "FS 顺序与省写、候场、X=0/2、公开文字及异树形回写通过"

def checkSupplies : IO Unit := do
  let one ← IO.ofExcept (Make.loadSlots "BTX" {y := "BTX.R2",x := ["BTX.R8","BTX.R11"]})
  let [r] := one.slots.filter (·.front == "传谣人") | throw <| IO.userError "合计超限没有截顶"
  let writes := Make.writing one.slots r
  let options := ((List.range writes.size).filterMap writes.get).map Slot.sources
  check (r.sources.length == 2 && options.length == 3 && options.contains [] &&
    options.contains r.sources && options.contains r.sources.reverse) "未保留来源袋的全部写法"
  let two ← IO.ofExcept (Make.loadSlots "MC" {y := "MC.R5",x := ["MC.R7","MC.R9"]})
  let [p,q] := two.slots.filter (·.front == "亲友") | throw <| IO.userError "未保留两个不同来源"
  check (p.sources != q.sources && (Make.writing two.slots p).size == 1 &&
    (Make.writing two.slots q).size == 1) "多来源被错误省写"
  let btx ← branch {s0 with m := "BTX",calendar := [],board := s0.board.take 2} one
  let c ← take btx 0
  verifyWire c
  IO.println "BTX 截顶 1 槽、来源 3 写法，MC 亲友 2 槽各只 1 写法"

def checkExceptions : IO Unit := do
  let mimic := ("模仿犯","都市")
  let plus ← IO.ofExcept (Make.loadSlots "BTX+" {y := "BTX+.R2",x := ["BTX+.R6","BTX+.R11"]})
  let s := {s0 with m := "BTX+", calendar := [],board := s0.board.take 3 ++ [mimic]}
  let f ← branch s plus
  let copied ← take f (6*(2+3*3))
  let extra := Key.fld copied "extra"
  check (Key.fld extra "t" == .str "模仿犯" && Key.fld extra "copy" == .str "男学生")
    "BTX+ 复制平民后覆盖错误"
  verifyWire copied
  let ll ← IO.ofExcept (Make.loadSlots "LL" {y := "LL.R4",x := ["LL.R7","LL.R9"],added := some "主谋"})
  let names := s0.board ++ [("护士","医院"),("局外人","学校")]
  let f ← branch {s0 with m := "LL",d := none,calendar := [],board := names} ll
  let common ← take f (120 * ll.outsiders.idxOf "主谋")
  let masters := (rows common "roster").filter fun row => Key.fld (Key.fld row "role") "front" == .str "主谋"
  check (masters.length == 2 && (masters.map fun row => (rows row "sources").length).mergeSort == [0,1])
    "局外人与追加同面时来源错误"
  verifyWire common
  let cs ← IO.ofExcept ((Json.parse (← IO.FS.readFile "tests/configs.json")).bind Json.getArr?)
  let some ahr := cs.toList.find? (fun j => Key.fld j "m" == .str "AHR") | throw <| IO.userError "缺 AHR"
  let withCopy := fun who =>
    let cs := rows ahr "roster" ++ [Make.cardJson [mimic] [("模仿犯",none)] "模仿犯"]
    (ahr.setObjVal! "roster" (toJson cs)).setObjVal! "extra" (Json.mkObj [("copy",Json.str who)])
  legal (withCopy "医生")
  check (!(Rule.Casting.parse (withCopy "女学生")).isOk) "复制固定爱丽丝缺失少女限制"
  IO.println "BTX+ 复制后覆盖、LL 局外人与追加同面、AHR 复制双面与固定少女有别"

end Audit.Corners

def main : IO Unit := do
  Audit.Corners.checkFs
  Audit.Corners.checkSupplies
  Audit.Corners.checkExceptions
