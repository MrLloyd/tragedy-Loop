import Model.Plan
namespace Forward

def Seat.name : Seat → String
  | .author => "J"
  | .hero i => toString i.val
def job (op : Program) : Frame := .run op

def Core.record (p : Core) (js : List Job) :=
  {p with records := p.records ++ js.map fun j => (Timing.mk p.loop p.day p.phase,j)}

def Core.past (p : Core) (name : String) (span := "轮") : List (List String) :=
  p.records.filterMap fun (t,j) =>
    if j.name == name && (span == "局" || (t.loop == p.loop && (span == "轮" ||
       (t.day == p.day && (span == "日" || t.point == p.phase))))) then some j.args else none

def Core.push (p : Core) (fs : List Frame) := {p with stack := fs ++ p.stack}

def Core.batch (p : Core) (index : Nat) (src : String) (rs : List Request)
    (moves : List Move := []) (tail : List Program := []) (complete : List Completion := []) (ms : List Message := []) (writes : List Job := []) :=
  p.push [.submit ⟨index,src,p.board,rs,moves,tail,complete,ms,writes⟩]

def Core.origin (p : Core) (c : Config) (a : String) :=
  if a == "手下" then p.henchman else
  if a == "临时工？" then some "都市" else (c.find a).bind Casting.origin

def Core.attach (p : Core) (a : String) :=
  let ex := p.board.ex
  {p with board := {p.board with ex := ((ex.map Prod.fst).foldl max 0 + 1,a)::ex}}

def Core.leaderName (p : Core) (delta := 0) :=
  toString (((p.leader.getD 0).val + delta) % 3)

def Core.traitors (p : Core) (c : Config) : Seats :=
  let suppressed := c.y == "LL.R5" && c.entities.any fun a =>
    currentRole c p.board a == some "关键人物" && p.board.count a "希" > 0
  if suppressed then [] else
    (heroes.zip ((p.letters.map LetterOrder.letters).getD [])).filterMap fun (i,l) =>
      if c.x.contains (if l == "A" then "LL.R10" else if l == "B" then "LL.R11" else "LL.R8")
      then some i else none

def Core.checkLock (p : Core) (c : Config) : Core := Id.run do
  if p.lock.isSome || c.m != "LL" then return p
  let some o := p.letters | return p
  let which := if p.phase == "9" && (p.past "死亡" "局").eraseDups.length >= 5 then "A"
    else if p.phase == "6" && (p.past "沟通" "局").eraseDups.length >= 6 then "B" else ""
  let some who := heroes[o.letters.idxOf which]? | return p
  if (p.traitors c).contains who then return {p with lock := some [who]}
  return p

def choose (who : Seats) (xs : List Value) (run : Value → Change) : Except String Live :=
  match xs with
  | [] => .error "选择域为空"
  | x::rest => .ok (.pick who x rest run)

def ai (v : Value) := match v with | .choice k xs => (k,xs) | _ => ("",[])

def Core.schedule (p : Core) (n loop day : Nat) (point : String) (payload : Job) :=
  {p with tasks := ⟨⟨loop,day,point⟩,n,payload⟩ :: p.tasks}

def Core.write (p : Core) (c : Config) (n : Nat) (j : Job) : Core :=
  let q := p.record [j]
  match j.name,j.args with
  | "移交EX",[id,t] =>
    let ex := p.board.ex.map fun (i,a) => (i,if toString i == id then t else a)
    {q with board := {p.board with ex}}
  | "移动原点",[a,z] => {q with limits := {p.limits with origins := (a,z)::p.limits.origins}}
  | "附着",[a] => q.attach a
  | "世界移动",_ => if (p.past "世界移动" "日").isEmpty then q else p
  | "授牌",_ => q.schedule n (p.loop+1) 1 "发牌" ⟨"希望",[]⟩
  | "封锁",[z] => {q with limits := {p.limits with blocked := z::p.limits.blocked}}
  | "立即结束",_ => q.schedule n p.loop p.day "事件尾" j
  | "主死",_ => q.schedule n p.loop p.day "日末" j
  | "揭示",[_,"密钥"] =>
    if p.loop <= 2 then
      (q.record [⟨"密钥",[toString (p.day+1)]⟩]).schedule n p.loop (min c.days (p.day+1)) "日末" ⟨"主死",[]⟩
    else q
  | "取消禁行",[a] => {q with limits := {p.limits with free := a::p.limits.free}}
  | "保护",[a] => {q with limits := {p.limits with protection := a::p.limits.protection}}
  | "军人",_ => {q with limits := {p.limits with soldier := true}}
  | "移除",[a] =>
    let loc := p.board.loc.map fun (t,z) => (t,if t == a then "移除" else z)
    let ex := p.board.ex.map fun (i,t) => (i,if t == a && c.m == "HSA" then "库存" else t)
    {q with board := {p.board with loc,ex}}
  | "回手",[owner,k,i] =>
    let zones := p.board.zones.map fun (a,z) =>
      (a, if a.owner.name == owner && a.kind == k && toString a.serial == i && z == .used then .hand else z)
    {q with board := {p.board with zones}}
  | _,_ => q

def skills (c : Config) (p : Core) (_a r : String) : List String := Id.run do
  let mut names := [r]
  let b := p.board
  if r == "不安定因子" then
    if (effective c b "学校").p >= 2 then names := "传谣人" :: names
    if (effective c b "都市").p >= 2 then names := "关键人物" :: names
  if r == "怪杰" && p.day % 3 == 0 then names := ["主谋","传谣人","杀人狂"] ++ names
  if r == "无面者" then names := (if b.meter.getD 0 <= 1 then "传谣人" else "深潜者") :: names
  if names.contains "深潜者" then names := "主谋" :: names
  if r == "偏执狂" && c.x.contains "WM.R10" then names := "关键人物" :: names
  return names

def Effect.verb : Effect → String
  | .kill _ => "死亡"
  | .protagonist => "主人公死亡"
  | .failure => "失败"
  | .revive _ => "复活"
  | .add _ => "加"
  | .remove _ => "减"
  | .transfer .. => "转移"
  | .meterUp | .meterDown => "槽"

def Frozen.backstage (f : Frozen) (c : Config) : List Message :=
  if !["轮初","触发","阶段强制"].contains f.source then [] else
    let source := fun a => (currentRole c f.before a).getD ""
    let tags := f.requests.map fun r =>
      let who := if f.source == "轮初" && r.src == "因果线" then
          match r.effect with
          | .add (a,_) => "因果线/" ++ a
          | _ => "因果线"
        else
        if source r.src == "" then r.src else r.src ++ "/" ++ source r.src
      who ++ "/" ++ r.effect.verb
    let effects := (tags ++ f.moves.map (fun m => m.source ++ "/移动")).mergeSort (· <= ·)
    if effects.isEmpty then [] else [⟨["J"],"幕后效果",effects.eraseDups⟩]

def Core.applyCommit (p : Core) (c : Config) (f : Frozen) (ap : Applied) : Change := Id.run do
  let b := ap.result.board
  let new := ap.result.demands.filter (!p.demands.contains ·)
  let deaths := ap.result.killed.map fun a => Job.mk "死亡" [a]
  let movements := ap.actual.map fun (src,a,z,ok) => Job.mk "移动" [src,a,z,toString ok]
  let rises := if b.meter.getD 0 > p.board.meter.getD 0 then [Job.mk "槽上升" [toString (p.board.meter.getD 0),toString (b.meter.getD 0)]] else []
  let children := ap.result.killed.filterMap fun a =>
    (currentRole c p.board a).map fun r => Job.mk "死时" (a :: r :: skills c p a r ++ [";"])
  let after := Frame.after f (if children.isEmpty then [] else
    [.phase (.death (children.flatMap Job.args))]) p.stack
  let next := {p with limits := {p.limits with hermit := false,origins := []},board := b, demands := p.demands ++ new,used := f.index :: p.used, stack := after}
  let updated := f.writes.foldl (fun q j => q.write c f.index j) next
  let mut msgs := f.messages ++ f.backstage c
  if !new.isEmpty then msgs := msgs ++ [announce (if new.contains "主人公死亡" then "主人公死亡" else "失败") []]
  if let some a := ap.follow then
    if (movementOptions c p.board p.limits f.moves).length > 1 then msgs := msgs ++ [⟨heroes,"跟随",[a]⟩]
  return (((updated.record (deaths ++ movements ++ rises)).checkLock c),msgs)

def frames (c : Config) (p : Core) (f : Frame) (onCommit : Change → Change) : Except String Live := do
  match f with
  | .submit frozen =>
    let options ← f.execute c p.board p.limits p.used
    let first::rest := options | throw "空提交"
    if rest.isEmpty then return .auto fun _ => onCommit (p.applyCommit c frozen first)
    choose heroes (options.map fun a => .choice "跟随" a.follow.toList) fun v =>
      let a := options.find? (fun a => a.follow.toList == (ai v).2)
      onCommit (p.applyCommit c frozen (a.getD first))
  | _ =>
    let (fs,rs) := Frame.resume (p.lock.isSome || !p.demands.isEmpty) f
    return .auto fun _ => ((p.push fs).record rs,[])

end Forward
