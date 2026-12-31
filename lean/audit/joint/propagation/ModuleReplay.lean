import Protagonist.ModuleSupport

/-! 真实路径只为审查端提供见证。被测关系只拿 groupedView 经 intake 切出的授权历史。
    独立比较到 301、311、80 前后、第二轮死时和另取合法护卫时的原位部分制作。 -/
open Lean Rule Joint Joint.ModuleSupport

namespace Audit.ModuleReplay
def check (b : Bool) (why : String) : IO Unit := do
  unless b do throw (IO.userError why)

def card (name role area : String) :=
  Json.mkObj [("name",.str name),("origin",.str area),("sources",.arr #[]),
    ("role",Json.mkObj [("front",.str role),("back",.null)])]

def hospital (protection traveler : Bool) (out : String) (plus := false) :=
  let m := if plus then "BTX+" else "BTX"
  let n := if protection then 3 else 1
  let entries := [card "医生" (if traveler then "时间旅者" else "平民") "医院",
    card "护士" (if protection then "邪教徒" else "平民") "医院",
    card "男学生" (if !protection then "邪教徒" else if traveler then "平民" else "时间旅者") "学校",
    card "职员" "传谣人" "都市",card "局外人" out "学校"] ++
    if protection then [card "刑警" "平民" "都市"] else []
  let event := Json.mkObj [("day",toJson n),("title",.str "医院事故"),("event",.str (m ++ ".E2")),
    ("actor",.str "医生"),("note",.str ""),("secret",.str "")]
  Json.mkObj [("m",.str m),("seats",toJson 4),("talk",toJson 0),("special",.str ""),
    ("loops",toJson (if protection then 1 else 2)),("days",toJson n),("calendar",toJson [event]),
    ("d",toJson 0),("title",.str ""),("y",.str (m ++ ".R3")),("x",toJson [m ++ ".R8",m ++ ".R11"]),
    ("roster",toJson entries),("extra",if plus then Json.mkObj [("t",.str "护士")] else Json.mkObj [])]

def hand (protection : Bool) (cycle day : Nat) (a : String) : Entries :=
  if protection && day < 3 then
    if a == "J" then
      [if day == 1 then ("竖向移动","刑警") else ("不安-1","都市"),
       ("禁止友好","学校"),("禁止不安","神社")]
    else if a == toString (day-1) then [("友好+2","刑警")]
    else [("友好+1",if a == "2" then "神社" else "学校")]
  else match a with
  | "J" => [("斜向移动","局外人"),("不安+1","医生"),
      (if !protection && cycle == 1 then "密谋+2" else "密谋+1","医院")]
  | "0" => [("不安+1","医生")]
  | "1" => [("友好+1","学校")]
  | _ => [("友好+1",if protection then "刑警" else "神社")]

def play (n : Machine.Normal) (a : String) (wanted : Entries) : Option Machine.Label :=
  (Rule.Space.injections wanted.length wanted).findSome? fun ls => do
    let args := Protocol.Arg.play (ls.map (·.1,1)) (ls.map Prod.snd)
    let label ← (Protocol.parseLabel n (toJson (Protocol.Wire.pick [a] args))).toOption
    guard (n.accepts label)
    return label

def value (s : Machine.State) (k : String) : Nat :=
  match s.now.lookup k with | some (.n n) => n | _ => 0

def request (conf : Json) (s : Machine.State) (a : String) (cut : Nat) : IO Query := do
  let j ← IO.ofExcept <| Protocol.groupedView Round.program s conf a (a == "joint") cut
  let q := (j.setObjVal! "audience" (.str a)).setObjVal! "authorized" (toJson (a == "joint"))
  let .accepted q ← IO.ofExcept <| intake q | throw (IO.userError "投影未受理")
  return q

structure Path where
  config : Json
  last : Machine.State
  stops : List (String × Nat)

def replay (conf : Json) (protection : Bool) (stopAt := "") : IO Path := do
  let mut s ← IO.ofExcept <| Flow.beginGame Round.program Round.extra conf
  let mut stops := []
  let mut police := false
  for _ in [:320] do
    let some n ← IO.ofExcept <| Machine.normalize Round.program s | break
    let cycle := value s "loop"
    let day := value s "day"
    let key := n.node.key
    let label? ← match n.mode with
    | .pick [a] =>
      if n.node.wire == "play" then pure (play n a (hand protection cycle day a))
      else if protection && !police && day == 3 && key == "六友好" then
        police := true
        pure ((Protocol.parseLabel n (toJson (Protocol.Wire.pick [a]
          (.choice "友好" ["刑警","2","医院","","医生"])))).toOption)
      else pure ((n.page 0 1).head?)
    | _ => pure ((n.page 0 1).head?)
    let some label := label? | throw <| IO.userError s!"缺标签 {key}/{cycle}/{day}"
    match Machine.step Round.program s label with
    | .error err => throw <| IO.userError s!"{s.log.length+1} {key} {repr label} {err}"
    | .ok next => s := next
    let k := s!"{cycle}/{day}/{key}"
    if ["七事件","七提交","七步尾","七死时","轮末","分流","友好提交"].contains key then
      stops := (k,s.log.length) :: stops
    if k == stopAt then break
  return ⟨conf,s,stops.reverse⟩

def audiences := ["0","1","2","joint"]
def Path.query (p : Path) (audience key : String) : IO Query := do
  let some cut := p.stops.lookup key | throw <| IO.userError s!"未出现 {key}，实录 {repr p.stops}"
  request p.config p.last audience cut

def roster (q : Query) := q.seed.board.map Prod.fst

def permits (q : Query) (role : String) (who := "局外人") (y := "BTX.R3") : Bool :=
  let roles := if role.isEmpty then [] else [(who,Slot.mk role none [])]
  (ModuleSupport.prepare q).keep y ["BTX.R8","BTX.R11"] (roster q) roles

def anniversary : IO Unit := do
  let p ← replay (hospital false true "关键人物" true) false
  IO.println s!"BTX+ {repr p.stops}"
  for a in audiences do
    let q ← p.query a "2/1/分流"
    let support := fun t => (ModuleSupport.prepare q).keep "BTX+.R3" ["BTX+.R8","BTX+.R11"]
      (roster q) [] none (some (Json.mkObj [("t",.str t)]))
    check (support "护士" && !(support "医生")) "BTX+ t 覆面时不能丢失医生的不死读点"
    IO.println s!"{a} 单点覆盖留护士，排医生"

def standard : IO Unit := do
  let p ← replay (hospital false true "关键人物") false
  IO.println s!"两轮 {repr p.stops}"
  (← IO.getStdout).flush
  for a in audiences do
    let q ← p.query a "1/1/七事件"
    let t := ModuleSupport.prepare q
    let actors := (roster q).filter fun who =>
      t.keep "BTX.R3" ["BTX.R8","BTX.R11"] (roster q) [] (some [(1,"医院事故","","BTX.E2",who)])
    check (actors == ["医生"]) s!"{a} 公告当事人 {repr actors}"
    check (permits q "平民" "医生" "BTX.R2" && permits q "时间旅者" "医生") "公告提前使用死亡"
    let impact ← p.query a "1/1/七提交"
    check (!(permits impact "" "医生" "BTX.R2") && !permits impact "平民" "医生" &&
      permits impact "时间旅者" "医生") "批后主线或不死不符"
    for role in ["关键人物","杀手","亲友"] do
      check (permits impact role) s!"主死遮蔽时误删 {role}"
    let unclosed ← p.query a "1/1/轮末"
    check (permits unclosed "亲友") "静默 80 后没有出口，不得依未收的负证排除"
    let closed ← p.query a "1/1/分流"
    check (!permits closed "亲友" && permits closed "关键人物" && permits closed "杀手") "轮末未区分亡友"
    let next ← p.query a "2/1/七提交"
    check (permits next "杀手" && permits next "关键人物") "第二轮死时尚未触发"
    let failure ← p.query a "2/1/七死时"
    check (!permits failure "杀手" && permits failure "关键人物") "第二轮死时失败须有关键"
    let q ← request p.config p.last a p.last.log.length
    check (exactView q.target p.last && permits q "关键人物" && !permits q "杀手") "两轮全史"
    IO.println s!"{a} 公告医生、死亡批 R3/时间旅者、主死遮蔽、轮末排亲友、第二轮锁定关键人物"

def guarded : IO Unit := do
  let mortal ← replay (hospital true false "杀手") true "1/3/七提交"
  let immortal ← replay (hospital true true "杀手") true "1/3/七提交"
  IO.println s!"保护 {repr mortal.stops}"
  for a in audiences do
    let before ← mortal.query a "1/3/七事件"
    let other ← immortal.query a "1/3/七事件"
    check (before == other && permits before "平民" "医生" && permits before "时间旅者" "医生")
      "保护公告仍有两个分支"
    let m ← mortal.query a "1/3/七提交"
    let i ← immortal.query a "1/3/七提交"
    check (m != i && permits m "平民" "医生" && !permits m "时间旅者" "医生" &&
      permits i "时间旅者" "医生" && !permits i "平民" "医生") "耗护与不耗护未区分"
    IO.println s!"{a} 保护前同观，扣护留平民，护不变留时间旅者"

end Audit.ModuleReplay

def main (args : List String) : IO Unit := do
  if args.isEmpty || args.contains "standard" then Audit.ModuleReplay.standard
  if args.isEmpty || args.contains "guarded" then Audit.ModuleReplay.guarded
  if args.isEmpty || args.contains "plus" then Audit.ModuleReplay.anniversary
