import Protagonist.ModuleEvents

/-! 轮末读取本轮结束盘，复原只从上一轮的快照取跨轮信息。
    “轮末”阶段本身尚未经过 80，不能用缺少亲友揭示排除。 -/
namespace Joint.ModuleSupport
open Support

def Test.deny (t : Test) (key : String) := Factor.unary key t.axis (!t.holds ·)

def settle (key : String) (want base : Bool) (ts : List Test) :=
  if base then [guardRow key want]
  else if want then someRows key ts else ts.map (·.deny key)

def Context.first (c : Context) (cycle : Nat) :=
  c.starts.find? fun sec => sec.start.post.cycle == cycle

def Context.happened (c : Context) (cycle : Nat) (titles : List String) :=
  c.events.any fun e => e.start.prior.cycle == cycle && e.announced && titles.contains e.code

def Context.prior (c : Context) (s : Section) (k : String) :=
  c.notifications.filter fun r => r.kind == k && r.index < s.start.index &&
    r.prior.cycle == s.start.post.cycle

def Context.initialArea (c : Context) (cycle : Nat) (a : String) : Option String :=
  match a with
  | "神灵" => some "神社"
  | "转校生" => some "学校"
  | "临时工？" => some "都市"
  | _ => (c.first cycle).bind fun o => o.start.post.places.lookup a

/-- MZ.E3 的主死位置由 DeathTrigger.origin 读取当事人制作区。
    此处的临时工？与临时工共用日历键，不能把登场区代入。 -/
def fakeRows (c : Context) (p : Scope) (e : Section) : List Factor :=
  if p.m != "MZ" || !(e.has "主人公死亡") then [] else
  let b := e.start.prior
  let ts := items p e.date e.code
  [Factor.unary (e.tag ++ "/伪造主死") (dayAxis e.date ts) fun i =>
    (readItem ts i).any fun t =>
      t.key != "MZ.E3" || (c.initialArea b.cycle t.actor).all fun z =>
        Make.boards.contains z && 2 ≤ b.areaPlot p.plan.y z]

def deadFriendRows (p : Scope) (s : Section) : List Factor :=
  let atEnd := s.start.post
  let label := "G9/80/亲友/" ++ toString s.start.index
  if s.exit.isNone then [] else
  atEnd.dead.map fun a =>
    let reported := s.body.any fun r => r.msg == ("揭示",[a,"亲友"])
    (p.atRole atEnd a fun role => (role == "亲友") == reported).require label

def actualY (c : Context) (p : Scope) (s : Panel) : Option String :=
  if p.plan.x.contains "WM.R11" && (c.first s.cycle).any (fun o => 2 ≤ o.start.post.meter)
  then p.plan.y2.or (optionText p.extras "y2")
  else some p.plan.y

/-- 不含角色身份的部分可以直接取盘上布尔值。其余各项另接角色轴。 -/
def publicLoss (c : Context) (p : Scope) (s : Section) (y : String) : Bool :=
  let b := s.start.post
  let gone := b.dead.filter (b.zone · != "移除")
  let happened := c.happened b.cycle
  let side := (p.plan.x.contains "MZ.R8" && b.living.length ≤ 6) ||
    (p.plan.x.contains "MC.R10" && 12 ≤ (b.living.map b.uneasy).sum)
  side || match y with
  | "BTX.R3" | "BTX+.R3" => happened ["蝴蝶效应"]
  | "BTX.R4" | "BTX+.R4" | "MZ.R4" => 2 ≤ b.areaPlot p.plan.y "神社"
  | "MZ.R3" => (c.prior s "揭示").any fun r =>
    r.msg.2[1]?.any (["主谋","不安定因子","魔术师"].contains ·)
  | "MC.R1" => 3 ≤ b.meter
  | "MC.R2" => b.meter ≤ 1
  | "MC.R5" => b.cycle - 1 ≤ b.areaPlot p.plan.y "学校"
  | "WM.R1" => 5 ≤ b.living.countP (fun a => 1 ≤ b.localPlot a)
  | "WM.R3" => b.meter ≤ gone.length
  | "WM.R4" => b.meter ≤ b.areaPlot p.plan.y "神社"
  | "WM.R5" => c.notifications.any fun r => r.prior.cycle == b.cycle &&
      r.index < s.start.index && r.post.meter > r.prior.meter
  | "AHR.R1" => happened ["遗失物","遗言"]
  | "AHR.R4" => b.meter % 2 == 0
  | "AHR.R5" => b.cycle ≤ gone.length || 3 ≤ gone.length
  | "LL.R4" => happened ["遗言","代行者"]
  | _ => false

def individualLoss (c : Context) (p : Scope) (b : Panel) (y : String) : List Test :=
  let dead := b.dead.map fun a => p.atRole b a (["亲友","巫师","爱丽丝"].contains ·)
  let resident := b.living ++ b.dead.filter (b.zone · != "移除")
  let key := fun xs role =>
    (List.filter (fun a => 2 ≤ b.localPlot a) xs).map fun a => p.atRole b a (· == role)
  dead ++ match y with
  | "BTX.R1" | "BTX+.R1" | "LL.R1" => key b.living "关键人物"
  | "MZ.R2" => key resident "忍者"
  | "BTX.R2" | "BTX+.R2" | "WM.R2" | "LL.R3" =>
    (p.names.filter fun a => (c.initialArea b.cycle a).any fun z => 2 ≤ b.areaPlot p.plan.y z).map
      fun a => p.slot a fun slot =>
        (p.initial a slot).front == "魔女" && (p.initial a slot).back.isNone
  | "AHR.R3" => (resident.filter fun a =>
      a != "临时工？" && Make.ordinary a && 3 ≤ b.localPlot a + b.meter).map
      fun a => p.slot a fun slot => slot.front == "强迫症" && slot.back.isNone &&
        (slot.sources.isEmpty || slot.sources.contains ("AHR.R3",1))
  | _ => []

def endRows (c : Context) (p : Scope) (s : Section) : List Factor :=
  let b := s.start.post
  let old := !(c.prior s "失败").isEmpty && (c.prior s "主人公死亡").isEmpty
  let reported := s.has "失败"
  let tag := "G9/80/轮末/" ++ toString s.start.index
  deadFriendRows p s ++
    if old || (!reported && s.exit.isNone) then [] else
    match actualY c p b with
    | none => []
    | some y =>
      let bomb := ["BTX.R2","BTX+.R2","WM.R2","LL.R3"].contains y
      let unknown := bomb && p.names.any fun a => (c.initialArea b.cycle a).isNone
      if reported && unknown then []
      else settle tag reported (publicLoss c p s y) (individualLoss c p b y)

/-- 物理卡的 G6 授牌同种同席取或。正向 6 的私手前后均可夹有公共授牌。 -/
def grantRows (c : Context) (p : Scope) (s : Section) : List Factor :=
  let before := s.start.prior
  let b := s.start.post
  let tag := "G6/授牌/" ++ toString s.start.index
  let extra := p.plan.x.any (["BTX+.R13","AHR.R11","LL.R12"].contains ·)
  let later := 1 < b.cycle
  let last := b.cycle == c.header.loops
  let granted := fun card => s.body.any fun r => r.kind == "授予" && r.msg.2[1]? == some card
  let full := s.exit.isSome || s.body.any (·.kind == "盘面")
  let who := fun k => (b.living.filter fun a => later && k a).map fun a =>
    p.slot a fun slot => p.dealt b a slot == "因果残片"
  let dead := who before.dead.contains
  let high := who (fun a => before.live a && 2 ≤ before.friendly a)
  let story := if later && 3 ≤ before.meter then b.living.map fun a =>
      p.slot a fun slot => p.dealt b a slot == "叙述者"
    else []
  let due := (p.m == "AHR" || p.m == "LL") && c.happened (b.cycle-1) ["遗言"]
  let called := c.notifications.any fun r =>
    r.prior.cycle + 1 == b.cycle && r.kind == "友好声明" && r.msg.2.head? == some "AI"
  let positive := granted "希望+1"
  let negative := granted "绝望+1"
  let hope := if !full && !positive || (positive && called) then []
    else settle (tag ++ "/希") positive ((last && extra) || (due &&
      (c.events.any fun e => e.start.prior.cycle + 1 == b.cycle && e.code == "遗言" &&
        e.announced && !p.names.contains "黑猫"))) (high ++ story)
  let despair := if !full && !negative then [] else settle (tag ++ "/绝") negative
    ((p.m == "AHR" && b.cycle == 1) || (extra && b.cycle % 2 == 0)) dead
  (if positive && due then [] else hope) ++ despair

def startRows (c : Context) (p : Scope) (s : Section) : List Factor :=
  let before := s.start.prior
  let b := s.start.post
  let tag := "轮初/" ++ toString s.start.index
  let after := (s.body.getLast?.map (·.post)).getD b
  let hosts := after.attached.filter (fun (a,_) => Make.boards.contains a)
  let ghost := p.plan.y == "HSA.R3"
  let witch := p.plan.x.contains "HSA.R12"
  let limits := if hosts.isEmpty then [] else
    [guardRow (tag ++ "/附区次数") ((hosts.map Prod.snd).sum ≤ ghost.toNat + witch.toNat)]
  let hostRows := hosts.flatMap fun (z,n) =>
    let candidates := p.names.filter fun a => (c.initialArea b.cycle a).all (· == z)
    let source := fun k => someRows (tag ++ "/附区/" ++ z ++ k) (candidates.map fun a =>
      p.slot a fun slot =>
        let r := p.initial a slot
        r.back.isNone && ((ghost && r.front == "鬼魂" && k != "魔女") ||
          (witch && r.front == "魔女" && k != "鬼魂")))
    if n == 1 then source "" else source "鬼魂" ++ source "魔女"
  let counters := if s.exit.isNone then [] else
    let prior := b.cycle > 1
    let bound := p.plan.x.contains "BTX.R6" || p.plan.x.contains "BTX+.R6"
    let inc := prior && p.plan.x.contains "MC.R12" && before.meter ≤ 2
    let meterOK := after.meter == b.meter + (if inc then 1 else 0)
    let karmic := b.living.all fun a =>
      let wanted := if bound && prior && 0 < before.friendly a then 2 else 0
      let actual := after.count a "不安"
      actual == wanted || (a == "学者" && actual == wanted + 1)
    let mz := p.plan.y == "MZ.R1" || p.plan.x.contains "MZ.R11"
    let available := b.living.filter before.dead.contains
    let forced := if mz && prior && !available.isEmpty then 1 else 0
    let cards := after.attached.filter (fun (a,_) => !Make.boards.contains a)
    let valid := cards.length == forced && cards.all (fun (a,n) => n == 1 && available.contains a)
    [guardRow (tag ++ "/强制") (meterOK && karmic && valid)]
  grantRows c p s ++ counters ++ limits ++ hostRows

end Joint.ModuleSupport
