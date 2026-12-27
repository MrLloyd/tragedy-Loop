import Model.EventFlow
import Model.Solitude
namespace Forward

def adjacent (z : String) := if boards.contains z then
  [direction z ["横向移动"],direction z ["竖向移动"]] else []

def treeChoices (b : Board) :=
  let a := "御神木"
  ((b.atArea (b.position a)).erase a).flatMap fun t =>
    (kinds.filter (b.count a · > 0)).map fun k =>
      Part.mk ["J"] [t,k] [⟨a,.transfer (a,k) (t,k),1⟩] [] [] [] [] none

def alonePart (c : Config) (b : Board) (a z : String) : Part :=
  let cards := b.live.map (fun t => Living.mk t (if a == t then z else b.position t))
  let req : Option DeathRequest := match forcedKiller c.m cards a with
    | .ok r => r
    | .error _ => solitary c.m ((c.roles.find? (·.name == "杀人狂")).map Identity.key |>.getD "") cards ⟨a,z⟩
  {rs := req.toList.map fun r => kill r.holder r.victim}

def zombieTargets (c : Config) (b : Board) :=
  boards.flatMap fun z =>
    let here := b.atArea z
    let dead := corpses c b z
    let isZ := fun a => currentRole c b a == some "丧尸" || (a.contains '#' && c.y == "HSA.R1")
    if 2 * (here.filter isZ).length + (dead.filter isZ).length > here.length then here else []

def forcedParts (c : Config) (p : Core) : List (Completion × List Part) := Id.run do
  let b := p.board
  let x := b.meter.getD 0
  let mut groups : List (Completion × List Part) := []
  for a in b.live do
    let origins := abilityOrigins b a
    let has := (skills c p a ((currentRole c b a).getD "")).contains
    let u := (effective c b a).u
    if p.phase == "5" then
      if has "心理医生" && x >= 1 then
        groups := (.normal ["J",a,"减不安"],(options "J" ((origins.flatMap b.atArea).erase a) fun t => {rs := [sub a t "不安"]})) :: groups
      if has "胆小鬼" && u >= 2 then
        groups := (.normal ["J",a,"移动"],(origins.flatMap fun z => (adjacent z).map fun t =>
          {who := ["J"],args := [z,t],moves := [⟨a,a,t⟩],writes := [⟨"移动原点",[a,z]⟩]})) :: groups
      if a == "御神木" && (traits c b a).any (·.endsWith "无视友好") then groups := (.normal ["J",a,"移交"],treeChoices b) :: groups
    if p.phase == "9" then
      if has "杀人狂" then
        groups := (.normal ["J",a,"杀人狂"],(if origins.length > 1 then options "J" origins (alonePart c b a)
                   else [alonePart c b a (b.position a)])) :: groups
      if a == "临时工" && b.total a >= 3 then groups := (.normal ["J",a,"临时工"],[{rs := [kill a a]}]) :: groups
      if has "目击者" && u >= 4 then groups := (.normal ["J",a,"目击者"],[{rs := [kill a a,gain a]}]) :: groups
      if (has "魔笛手" || has "投毒者") && x >= 2 && !(p.past "完成").contains ["J",a,"强制死"] then
        groups := (.normal ["J",a,"强制死"],(options "J" (origins.flatMap b.atArea).eraseDups fun t =>
          {rs := [kill a t]})) :: groups
      if has "投毒者" && x >= 4 then groups := (.normal ["J",a,"投毒者"],[{rs := [loss a]}]) :: groups
      if a == "UP主" && (p.past "发生").head?.any (fun xs => xs[1]? == some (toString p.day)) then
        groups := (.normal ["J",a,"附着"],(options "J" (b.live.filter fun t => hasAttribute t "少女" || hasAttribute t "少年")
          fun t => {writes := [⟨"附着",[t]⟩]})) :: groups
  if p.phase == "5" then
    for a in b.dead do
      if currentRole c b a == some "鬼魂" then
        groups := (.normal ["J",a,"鬼魂"],(options "J" (b.live.filter fun t => b.position t == b.position a || p.origin c a == some (b.position t))
          fun t => {rs := [add a t "不安"]})) :: groups
  if p.phase == "9" then
    if c.m == "HSA" && !(zombieTargets c b).isEmpty then groups := (.normal ["J","丧尸","丧尸击杀"],(options "J" (zombieTargets c b) fun t => {rs := [kill "丧尸" t]})) :: groups
  return groups

def cursed (c : Config) (p : Core) (n : Nat) : Except String Live :=
  let b := p.board
  let attached := b.ex.filter (fun (_,t) => c.entities.contains t)
  let sites := b.ex.filter (fun (_,t) => boards.contains t)
  let parts := sites.map fun (i,z) =>
    let targets := b.atArea z
    if targets.isEmpty then [({writes := [⟨"无目标",[toString i]⟩]} : Part)] else
      options "J" targets fun t => {writes := [⟨"移交EX",[toString i,t]⟩]}
  joint "地缚" parts fun xs =>
    let old := attached.map fun (i,_) => toString i
    let req := attached.map fun (i,t) => kill (toString i) t
    p.submitParts c n "附身" ({rs := req}::xs) (if old.isEmpty then [] else [.phase (.detach old)])

def detach (b : Board) (old : List String) : Board :=
  let ex := b.ex.map fun (i,t) =>
    let z := b.position t
    (i,if old.contains (toString i) then (if boards.contains z then z else "库存") else t)
  {b with ex}

def deathsTogether (c : Config) (p : Core) (n : Nat) (args : List String) : Except String Live := do
  let b := p.board
  let mut groups : List (List Part) := []
  let mut more : List Program := []
  let parts := args.foldr (fun t acc => if t == ";" then []::acc else (t :: acc.headD [])::acc.tail) ([] : List (List String))
  for xs in parts do
    let a := xs.headD ""
    let r := xs[1]?.getD ""
    let has := (xs.drop 2).contains
    if has "关键人物" then groups := [{rs := [⟨a,.failure,1⟩]}]::groups
    if has "深潜者" then groups := [{reveal a r with rs := [gain a]}]::groups
    if has "魔术师" then groups := [{rs := [sub a a "不安" (b.count a "不安")]}]::groups
    if has "密钥" then groups := [reveal a "密钥"] :: groups
    if has "布道者" then
      groups := (options "J" ((abilityOrigins b a).flatMap b.atArea) fun t => {rs := [add a t "绝"]}) :: groups
      more := .phase (.world a) :: more
    for t in b.live do
      let current := currentRole c b t
      if (has "心上人" && current == some "求爱者") || (has "求爱者" && current == some "心上人") then
        groups := [{rs := [add a t "不安" 6]}]::groups
      if has "网络名流" && p.origin c t == p.origin c a then groups := [{rs := [add a t "不安"]}]::groups
  if groups.isEmpty then return .auto fun _ => (p,[])
  joint "死亡后续" groups fun xs => p.submitParts c n "触发" xs more

/-- 阶段尾的槽阈值与请求。只读取其他效果全部完成后的盘面。 -/
def closeDay (c : Config) (p : Core) (n : Nat) : Core :=
  let dayEndRules : List (String × Nat × Request) := [("WM", 4, loss "WM")]
  let rs := dayEndRules.filterMap fun (m,minMeter,r) =>
    if c.m == m && p.board.meter.any (· >= minMeter) then some r else none
  let q := {p with stack := [job (.phase .nextDay)]}
  if rs.isEmpty then q else
    let done := rs.map fun r => Completion.normal ["J",r.src,r.src]
    (q.push [job (.action .exitStep)]).batch n "阶段尾" rs (complete := done)

def nextDay (c : Config) (p : Core) : Core :=
  if p.day >= c.days then {p with phase := "轮末",demands := "最终日完"::p.demands,stack := [job (.ending .loopEnd)]}
  else
    let d := p.day+1
    let blocked := p.records.filterMap fun (t,r) =>
      if r.name == "封锁" && t.loop == p.loop && t.day + 2 >= d then r.args.head? else none
    let locked := (p.past "次日禁移").filterMap fun xs => if xs[1]? == some (toString d) then xs.head? else none
    {p with day := d,phase := "1",limits := {p.limits with blocked,locked},stack := [job (.action .appear),job (.action .morning),job (.action .startPlay)]}

def phaseInstruction (s : State) (p : Core) (j : PhaseOp) : Except String Live := do
  let c := s.config
  let n := s.log.length
  match j with
  | .rotate =>
    let leader := some (⟨((p.leader.getD 0).val+1)%3,Nat.mod_lt _ (by decide)⟩ : Hero)
    let extra := if c.m == "HSA" then [job (.action .exitStep)] else []
    let q := ({p with phase := "9",leader,stack := [job (.phase .dusk)] ++ extra ++ [job (.phase .forced),job (.action .exitStep),job .optional]} : Core).checkLock c
    return .auto fun _ => (if q.lock.isSome then {q with stack := [job (.action .exitStep)]} else q,[])
  | .nextDay => return .auto fun _ => (nextDay c p,[])
  | .dusk =>
    if p.lock.isSome then return .auto fun _ => (p,[])
    if c.m == "HSA" then return ← cursed c p n
    let moved := c.m == "AHR" && !(p.past "世界移动" "日").isEmpty
    return .auto fun _ => (if moved then p.batch n "日槽" [gain "日槽"] else p,[])
  | .detach ids => return .auto fun _ => ({p with board := detach p.board ids},[])
  | .forced =>
    if p.lock.isSome then return .auto fun _ => (p,[])
    let (due,tasks) := takeDue ⟨p.loop,p.day,if p.phase == "9" then "日末" else p.phase⟩ p.tasks
    let q := {p with tasks}
    let requests := due.filterMap fun t => if t.name == "主死" then some (loss t.name) else none
    let (sources,parts) := (forcedParts c p).unzip
    joint "强制" parts fun xs => q.submitParts c n "阶段强制" ({rs := requests}::xs) [] sources
  | .death args => deathsTogether c p n args
  | .world _ =>
    return .pick ["J"] (.choice "放弃" []) [.choice "移动" []] fun v =>
      (if (ai v).1 == "移动" then p.record [⟨"世界移动",[]⟩] else p,[⟨["J"],"选择",[(ai v).1]⟩])
end Forward
