import Protagonist.ModuleSupport

/-! 载入正向审查的独立合法输入。完整制作仅用来取得反误删的真实原位，
    并作为正向重放的见证。各受测分支只取该时点经授权的投影。 -/
open Lean Rule Joint Joint.ModuleSupport

namespace Audit.ModuleMatrix

def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw <| IO.userError why

def get (j : Json) (k : String) := (j.getObjVal? k).toOption.getD Json.null
def name (j : Json) (k : String) := (j.getObjValAs? String k).toOption.getD ""
def array (j : Json) (k : String) := (j.getObjValAs? (List Json) k).toOption.getD []

def card (a : Json) : Option (String × Slot) := do
  let role := get a "role"
  guard (role != .null)
  return (name a "name",⟨name role "front",(role.getObjValAs? String "back").toOption,
    (a.getObjValAs? (List (String × Nat)) "sources").toOption.getD []⟩)

def dates (c : Json) : Make.Calendar :=
  (array c "calendar").map fun d =>
    ((d.getObjValAs? Nat "day").toOption.getD 0,name d "title",name d "note",name d "event",name d "actor")

def request (conf : Json) (s : Machine.State) (a : String) : IO Query := do
  let j ← IO.ofExcept <| Protocol.groupedView Round.program s conf a (a == "joint") s.log.length
  let q := (j.setObjVal! "audience" (.str a)).setObjVal! "authorized" (toJson (a == "joint"))
  let .accepted q ← IO.ofExcept <| intake q | throw (IO.userError "投影未受理")
  check (exactView q.target s) "授权全等"
  return q

def phase (s : Machine.State) :=
  match s.now.lookup "phase" with | some (.key _ k) => k | _ => ""

def setup (c : Json) : IO Structure := do
  let xs ← IO.ofExcept (c.getObjValAs? (List String) "x")
  let ex := get c "extra"
  let plan : Structure :=
    {y := name c "y",x := xs,b := optionNumber (some ex) "b",
     added := optionText (some ex) "added",y2 := optionText (some ex) "y2"}
  IO.ofExcept <| Make.loadSlots (name c "m") plan

/-- 审查才持有正向状态和实授槽。对齐当前盘的存活域与每张制作卡实际读面。 -/
def aligned (tag : String) (q : Query) (s : Machine.State) (p : Scope) : IO Unit := do
  if p.m == "FS" then return
  let b := q.target.head!.msgs.foldl Panel.step {}
  let snap := Machine.snapshot s
  let .many .seq _ xs ← IO.ofExcept (eval Round.program.library snap [] Deal.live)
    | throw (IO.userError "正向在场表")
  let live := xs.filterMap fun | .key _ a => some a | _ => none
  let whom := if p.names.contains "临时工" then "临时工？" :: p.names else p.names
  check (phase s == b.phase && live.mergeSort == b.living.mergeSort) s!"{tag} 阶段、存活不符"
  for a in whom do
    let .key _ actual ← IO.ofExcept (eval Round.program.library snap [] (Deal.current (Casting.card a)))
      | throw (IO.userError "正向读面")
    let [slot] := p.options a | throw (IO.userError s!"{a} 原槽不唯一")
    check (p.current b a slot == actual) s!"{tag} 第{s.log.length}步 {a} 读面与正向{actual}不符"

def switchCards (xs : Assigned) (a b : String) := xs.map fun (k,v) =>
  (if k == a then b else if k == b then a else k, v)

/-- 切到每次曝光前、后，用同一授权完整列检查另一种制作何时被排除。 -/
def compareAt (tag : String) (k : Nat) (c : Context) (plan : Structure) (ns : List String)
    (assigned : Assigned) (ds : Make.Calendar) (ex : Json) : IO Unit := do
  let hold := fun p xs calendar => c.keep p.y p.x ns xs calendar (some ex) (some p)
  let testAt := fun before after b key =>
    if k == before || k == after then check (b == (k == before)) s!"{tag} {key} {k}步 支持={b}"
    else pure ()
  match tag with
  | "MZ-6" | "MZ-7" =>
    let real := ds.map fun (d,t,n,_,a) => (d,t,n,"MZ.E8",a)
    testAt 39 41 (hold plan [] (some real)) "伪造自杀和真自杀"
  | "MC-8" | "MC-9" =>
    let other ← IO.ofExcept (Make.loadSlots "MC" {y := "MC.R5",x := ["MC.R11","MC.R9"]})
    testAt 41 44 (hold other [] none) "医院亡者的实不安清空"
  | "HSA-10" | "HSA-11" =>
    let other := switchCards assigned "职员" "男学生"
    testAt 4 10 (hold plan other none) "地缚原始持有人"
  | "WM-12" | "WM-13" =>
    let other := switchCards assigned "女学生" "男学生"
    testAt 38 39 (hold plan other none) "无视友好"
  | "AHR-14" | "AHR-15" =>
    let other ← IO.ofExcept (Make.loadSlots "AHR" {y := "AHR.R4",x := ["AHR.R7","AHR.R12"]})
    testAt 61 62 (hold other [] none) "移界后的爱丽丝"
  | "LL-16" | "LL-18" =>
    let other ← IO.ofExcept (Make.loadSlots "LL" {y := "LL.R3",x := ["LL.R10","LL.R12"]})
    testAt 46 50 (hold other [] none) "资格排除C"
  | "HSA群众医院" | "HSA群众学校" =>
    let other := ds.map fun (d,t,n,event,actor) =>
      (d,t,n,event,if actor == "医院" then "学校" else "医院")
    testAt 33 44 (hold plan [] (some other)) "群众限度"
  | "LL希望" | "LL无压制" =>
    let other := switchCards assigned "女学生" "巫女"
    testAt 46 50 (hold plan other none) "关键希望压制"
  | _ => pure ()

def test (tag : String) (c : Json) (s : Machine.State) (plan : Structure) : IO Unit := do
  let cards := array c "roster"
  let ns := cards.map (name · "name")
  let given := cards.filterMap card
  let ds := dates c
  let ex := get c "extra"
  for a in ["0","1","2","joint"] do
    let q ← request c s a
    let context := ModuleSupport.prepare q
    if a == "joint" then
      let [p] := scopes (name c "m") [plan] ns given (some ds) (some ex)
        | throw (IO.userError "完整制作未定")
      aligned tag q s p
    compareAt tag s.log.length context plan ns given ds ex
    let trial := fun assigned calendar more => context.keep plan.y plan.x ns assigned calendar more (some plan)
    let first := trial [] none none
    let mid := trial (given.take (given.length / 2)) (some ds) none
    let full := trial given (some ds) (some ex)
    if !first || !mid || !full then
      let ps := scopes (name c "m") [plan] ns given (some ds) (some ex)
      for p in ps do
        let fs := context.factors p
        let reduced := Support.Network.run (Support.Network.build 0 (seed fs) fs)
        IO.println s!"末次域 {repr reduced.domain} 轨迹 {repr reduced.trail}"
        for f in fs do
          if f.table.rows.isEmpty then IO.println s!"空表 {f.reason}"
      throw <| IO.userError s!"{tag} {a} 步 {s.log.length} 实证误删 结构={first} 半配={mid} 全配={full}"
    if tag.startsWith "银弹" && s.log.length == 39 then
      check (context.events.any Section.announced) "银弹缺第 39 步发生公告"
    if tag.startsWith "银弹" && (s.log.length == 38 || context.events.any Section.announced) then
      let replaced := ds.map fun (d,title,note,k,actor) =>
        (d,title,note,k,if actor == "黑猫" then "小女孩" else "黑猫")
      let born := context.events.any fun e => !e.body.isEmpty || e.exit.isSome
      if s.log.length == 38 then
        check (!(context.events.any Section.announced) && trial [] (some replaced) none) "公告前提前排除"
      if s.log.length == 39 then
        check (born == (tag == "银弹黑猫")) "银弹入口槽时点"
        check (trial [] (some replaced) none == !born) "银弹公告与入口槽判别"
      if born then check (!(trial [] (some replaced) none)) "银弹与黑猫未区分"

def run (tag : String) (c : Json) (inputs : List Json)
    (inspect : Machine.State → IO Unit := fun _ => pure ()) (allowEmpty := false)
    (onSilver : Machine.State → IO Unit := fun _ => pure ()) : IO Unit := do
  let plan ← setup c
  let mut s ← IO.ofExcept <| Flow.beginGame Round.program Round.extra c
  let mut left := inputs
  let mut stops := []
  let mut done := false
  for _ in [:600] do
    let some n ← IO.ofExcept <| Machine.normalize Round.program s | break
    let label ← if n.mode == .auto then IO.ofExcept (Protocol.parseLabel n (.str "auto")) else do
      if allowEmpty && left.isEmpty then
        let some h := (n.page 0 1).head? | throw (IO.userError s!"{tag} 空域 {n.node.key}")
        pure h
      else
        let some j := left.head? | throw (IO.userError s!"{tag} 缺标签 {n.node.key}")
        IO.ofExcept (Protocol.parseLabel n j)
    if n.mode != .auto then left := left.drop 1
    let t ← IO.ofExcept <| Machine.step Round.program s label
    let last := (t.log.getLast?.map (·.messages)).getD []
    let silver := tag.startsWith "银弹" && t.log.length == 38
    if silver || (tag.startsWith "银弹" && t.log.length == 39) then onSilver t
    let atEnd := ["决战准备","C推理","终局"].contains (phase t)
    let fresh := phase s != phase t
    let write := last.any fun m => ["盘面","失败","主人公死亡","拒绝","揭示","友好声明"].contains m.kind
    if silver || n.node.point == 6 || n.node.point == 301 ||
        (fresh && ["1","轮末","5","8"].contains (phase t)) || atEnd ||
        (write && !fresh && ["5","6","7","9","轮初","轮末"].contains (phase t)) then
      test tag c t plan
      stops := t.log.length :: stops
    s := t
    if atEnd then
      done := true
      break
  check done "到达验收外部步界，非完成"
  inspect s
  IO.println s!"{tag} {phase s} 共 {s.log.length} 步，四授权 × 三档 {repr stops.reverse}"
  (← IO.getStdout).flush

def castAs (r : Json) (who : String) :=
  r.setObjVal! "role" (Json.mkObj [("front",.str who),("back",.null)])

def eventAs (c : Json) (title key actor : String) :=
  let es := (array c "calendar").map fun e =>
    ((e.setObjVal! "title" (.str title)).setObjVal! "event" (.str key)).setObjVal! "actor" (.str actor)
  c.setObjVal! "calendar" (toJson es)

def variants (rows : Array Json) (args : List String) : IO Unit := do
  if args.isEmpty || args.contains "mz-extra" then
    let p := rows[6]!
    for (k,title) in [("MZ.E10","连续杀人"),("MZ.E9","自白")] do
      let c := eventAs (get p "config") title k "医生"
      run ("MZ" ++ title) c (array p "inputs") (fun s => do
        for a in ["0","1","2","joint"] do
          let q ← request c s a
          let [e] := (ModuleSupport.prepare q).events | throw (IO.userError "缺真实事件")
          check (e.announced && e.has "无现象" && (e.has "揭示" == (k == "MZ.E9"))) "无现象与揭示"
          if k == "MZ.E9" then
            let plan ← setup c
            let ns := (array c "roster").map (name · "name")
            check (!((ModuleSupport.prepare q).keep plan.y plan.x ns []
              (some [(1,title,"","MZ.E3","医生")]) none (some plan))) "有揭示时伪造不能冒充"
      ) true
  if args.isEmpty || args.contains "hsa-extra" then
    let p := rows[10]!
    for area in ["医院","学校"] do
      let c := eventAs (get p "config") "死者默示录" "HSA.E5" area
      let endJ := toJson (Protocol.Wire.pick ["J"] (.choice "结束" []))
      run ("HSA群众" ++ area) c (array p "inputs" ++ [endJ]) fun s => do
        let q ← request c s "joint"
        let [e] := (ModuleSupport.prepare q).events | throw (IO.userError "缺群众事件")
        check (e.announced == (area == "医院")) "群众两密阈值"
  if args.isEmpty || args.contains "wm-extra" then
    let p := rows[12]!
    let old := get p "config"
    let rs := (array old "roster").map fun r => match name r "name" with
      | "医生" => castAs r "深潜者"
      | "刑警" => castAs r "关键人物"
      | "职员" => (castAs r "偏执狂").setObjVal! "name" (.str "情报商")
      | "巫女" => castAs r "平民"
      | _ => r
    let c := ((old.setObjVal! "roster" (toJson rs)).setObjVal! "x" (toJson ["WM.R11","WM.R9"])).setObjVal!
      "extra" (Json.mkObj [("y2",.str "WM.R1")])
    let picks := array p "inputs"
    let decline := toJson (Protocol.Wire.pick ["0","1","2"] (.choice "放弃" []))
    run "WM次轮更换Y" c (picks.take 10 ++ [decline] ++ picks.drop 10 ++ [decline]) fun s => do
      let plan ← setup c
      for a in ["0","1","2","joint"] do
        let q ← request c s a
        let ctx := ModuleSupport.prepare q
        let [x,y] := ctx.starts | throw (IO.userError "缺复原")
        check (x.start.post.meter == 0 && y.start.post.meter == 2) "拒绝与深潜者触发必须累计到次轮"
        let ns := rs.map (name · "name")
        let alt := {plan with y2 := some "WM.R5"}
        check (!(ctx.keep alt.y alt.x ns [] none none (some alt))) "WM.R5 上升应另报轮末失败"
  if args.isEmpty || args.contains "ll-extra" then
    let p := rows[16]!
    let old := get p "config"
    for main in [true,false] do
      let extra := Json.mkObj [("name",.str "巫女"),("origin",.str "神社"),("sources",.arr #[])]
      let rs := ((array old "roster") ++ [extra]).map fun r => match name r "name" with
        | "职员" => castAs r "杀手"
        | "女学生" => castAs r (if main then "关键人物" else "监视者")
        | "巫女" => castAs r (if main then "监视者" else "关键人物")
        | _ => r
      let c := (old.setObjVal! "y" (.str "LL.R5")).setObjVal! "roster" (toJson rs)
      let hope := toJson (Protocol.Wire.pick ["1"] (.play [("希望+1",1)] ["女学生"]))
      let steps := ((array p "inputs").take 9).set 5 hope
      run (if main then "LL希望" else "LL无压制") c steps fun s => do
        check (phase s == if main then "决战准备" else "C推理") "锁胜前压制"
        if !main then
          let some n ← IO.ofExcept (Machine.normalize Round.program s) | throw (IO.userError "缺C")
          let label ← IO.ofExcept <| Protocol.parseLabel n (toJson (Protocol.Wire.pick ["2"] (.choice "推理" ["医生"])))
          let t ← IO.ofExcept <| Machine.step Round.program s label
          check ((visible t "0").contains ("终局",["2"])) "C推理成功应独胜"
        else
          -- 只在审查端继续正向步骤。90/91/92 不交给求解器。
          let mut t ← IO.ofExcept <| Machine.step Round.program s ⟨.auto,[]⟩
          check (t.now.lookup "tokens" == some (.many .seq Deal.countT []) &&
            t.now.lookup "eligible" == some (.many .seq Deal.seatT (["0","1","2"].map (V.key "席"))))
            "清希望后资格应仍锁定"
          for r in rs do
            let some n ← IO.ofExcept (Machine.normalize Round.program t) | throw (IO.userError "缺题")
            let answer := Json.mkObj [("key",toJson [name r "name","单"]),("role",.str (name (get r "role") "front"))]
            let pick := Json.mkObj [("group",toJson ["0","1","2"]),("arg",Json.mkObj [("answer",answer)])]
            let a ← IO.ofExcept (Protocol.parseLabel n (Json.mkObj [("pick",pick)]))
            t ← IO.ofExcept <| Machine.step Round.program (← IO.ofExcept (Machine.step Round.program t a)) ⟨.auto,[]⟩
          check ((visible t "0").contains ("终局",["0","1","2"])) "清希望后应三席同胜"

def matrix (args : List String) : IO Unit := do
  let data ← IO.ofExcept <| Json.parse (← IO.FS.readFile "audit/isolated.json")
  for (row,i) in (array data "cases").zipIdx do
    let c := get row "config"
    if args.isEmpty || args.contains (toString i) || args.contains (name c "m") then
      run s!"{name c "m"}-{i}" c (array row "inputs")
  if args.isEmpty || args.contains "silver" then
    let data ← IO.ofExcept <| Json.parse (← IO.FS.readFile "audit/joint/frontier/silver.json")
    let c := get data "config"
    let ls := array data "inputs"
    let early := fun (cfg : Json) (s : Machine.State) => do
      ["0","1","2","joint"].mapM fun a => do
        let j ← IO.ofExcept <| Protocol.groupedView Round.program s cfg a (a == "joint") s.log.length
        return j.compress
    let before ← IO.mkRef ([] : List String)
    let after ← IO.mkRef ([] : List String)
    run "银弹小女孩" c ls (onSilver := fun s => do
      let ref := if s.log.length == 38 then before else after
      ref.set (← early c s))
    let change := (array c "calendar").map fun e => e.setObjVal! "actor" (.str "黑猫")
    let other := c.setObjVal! "calendar" (toJson change)
    run "银弹黑猫" other ls (onSilver := fun s => do
      let observed ← early other s
      if s.log.length == 38 then
        check ((← before.get) == observed) "银弹公告前四授权列不等"
      else
        let pairs := (← after.get).zip observed
        check (pairs.length == 4 && pairs.all fun (x,y) => x != y) "银弹入口差异未见"
        IO.println "银弹第 38 步四授权列全等，第 39 步黑猫多盘差，单独公告仍保留替换")
  variants (array data "cases").toArray args

end Audit.ModuleMatrix

def main (args : List String) : IO Unit := Audit.ModuleMatrix.matrix args
