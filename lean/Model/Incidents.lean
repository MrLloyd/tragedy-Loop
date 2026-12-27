import Model.Joint
import Model.Ending
namespace Forward

def crowd (code : String) : Option Nat :=
  match code with
  | "HSA.E5" | "HSA.E6" => some 2
  | "HSA.E7" => some 0
  | "HSA.E9" => some 1
  | _ => none

def hit (c : Config) (p : Core) (code name a detective : String) : Bool := Id.run do
  let b := p.board
  let z := b.position a
  let same := b.atArea z
  let isRole := fun t r => currentRole c b t == some r
  if !b.living a || (p.past "禁事件").contains [a] || (same.erase a).any (isRole · "预言家") then return false
  if isRole a "强迫症" || code == "AHR.E6" then return true
  if b.meter == some 0 && b.live.any (fun t => isRole t "侦探" &&
    (if t == "大人物" && detective != "" then detective else b.position t) == z) then return true
  if b.count a "绝" > 0 && same.any (isRole · "监视者") then return true
  let n := effective c b a
  let score := if ["阴谋活动","廷达罗斯之嗅","空想事件"].contains name then n.p else
    if name == "希望之光" || (c.m == "AHR" && b.meter.getD 0 % 2 == 1) then n.f else
    if a == "AI" then b.total a else
    if isRole a "祭品" || (c.y == "MC.R3" && ["连续杀人","自杀"].contains name)
      then n.u + (b.count a "密" - b.count a "希") else n.u
  let base := if a == "仙人" then c.extra.limit.getD 0 else limitOf a
  let k := if a == "教主" then 2 else 1
  let extra := if c.x.contains "MZ.R9" && isRole a "平民" && b.live.any (isRole · "预言家") then 1 else 0
  return score + extra + (if ["前兆","送葬","冲动杀人"].contains name then k else 0) >=
    base + (if name == "猎奇杀人" then k else 0)

def segments : EventName → Segment × List Segment
  | .«不安扩散» => (.«加二不安»,[.«他人密»])
  | .«医院事故» => (.«医院事故»,[])
  | .«失踪» => (.«自移»,[.«实区密»])
  | .«散播» => (.«减二友»,[.«他人友»])
  | .«自杀» => (.«自杀»,[])
  | .«谋杀» => (.«谋杀»,[])
  | .«远距离杀人» => (.«远距离杀人»,[])
  | .«蝴蝶效应» => (.«蝴蝶效应»,[])
  | .«邪气污染» => (.«邪气污染»,[])
  | .«希望之光» => (.«希望之光»,[])
  | .«绝望之暗» => (.«绝望之暗»,[])
  | .«伪装自杀» => (.«伪装自杀»,[])
  | .«伪造事件» => (.«伪造事件»,[])
  | .«暴乱» => (.«暴乱»,[])
  | .«破局» => (.«破局»,[])
  | .«自白» => (.«自白»,[])
  | .«连续杀人» => (.«连续杀人»,[])
  | .«阴谋活动» => (.«阴谋活动»,[])
  | .«前兆» => (.«前兆»,[])
  | .«可疑信件» => (.«可疑信件»,[.«禁移登记»])
  | .«封锁» => (.«封锁»,[])
  | .«恐怖袭击» => (.«恐怖袭击»,[])
  | .«猎奇杀人» => (.«连续杀人»,[.«加二不安»,.«他人密»])
  | .«银色子弹» => (.«银色子弹»,[])
  | .«亵渎杀人» => (.«亵渎杀人»,[])
  | .«孤守» => (.«孤守»,[])
  | .«死者默示录» => (.«群众死亡»,[.«五尸»])
  | .«污秽溢出» => (.«加二不安»,[.«版图密»])
  | .«疯狂之夜» => (.«疯狂之夜»,[])
  | .«言灵诅咒» => (.«言灵诅咒»,[])
  | .«诅咒活化» => (.«诅咒活化»,[])
  | .«送葬» => (.«送葬»,[])
  | .«发现» => (.«发现»,[])
  | .«廷达罗斯之嗅» => (.«廷达罗斯之嗅»,[])
  | .«灭绝之火» => (.«灭绝之火»,[])
  | .«疯狂杀人» => (.«疯狂杀人»,[])
  | .«集体自杀» => (.«集体自杀»,[])
  | .«冲动杀人» => (.«冲动杀人»,[])
  | .«奇点» => (.«奇点»,[])
  | .«次元断层» => (.«可移动世界»,[.«三种»])
  | .«次元歪曲» => (.«歪曲»,[.«他人友»])
  | .«次元转换» => (.«次元转换»,[])
  | .«空想事件» => (.«空想事件»,[])
  | .«遗失物» => (.«同区密»,[.«自移»])
  | .«遗言» => (.«遗言»,[])
  | .«隙间的阳光» => (.«隙间的阳光»,[])
  | .«代行者» => (.«代理»,[.«代理死亡»])
  | .«骤变» => (.«骤变»,[])

def incidentJob (code mode : String) (actors : List String) (parts : Segment × List Segment) : EffectPlan :=
  ⟨code,mode,"实",actors.headD "",actors[1]?.getD "","","",⟨parts.1,none⟩,parts.2.map (⟨·,none⟩)⟩

def occurrence (c : Config) (p : Core) (n : Nat) (d : Day) (e : Incident) (detective : String) : Change := Id.run do
  let b := p.board
  let actors := match crowd e.key with
    | some count => if (corpses c b d.actor).length >= count then [d.actor] else []
    | none => (if d.actor == "临时工" then ["临时工","临时工？"] else [d.actor]).filter
        (fun a => hit c p e.key e.name a detective)
  let ms := if detective == "" then [] else [Message.mk ["J"] "选择" [detective]]
  if actors.isEmpty then return (p,ms ++ [announce "事件" [d.title,"未发生"]])
  let k := ((p.past "发生" "局").filter (fun xs => xs.take 2 == [e.key,toString d.day])).length
  let record := [e.key,toString d.day,toString (k+1)] ++ actors
  let q := p.record [⟨"发生",record⟩]
  let inc := if d.actor == "黑猫" then 1 else if e.key == "MC.E8" then 2 else if e.key == "MC.E11" then 0 else 1
  let board := if c.m == "MC" then {b with meter := some (b.meter.getD 0+inc)} else b
  let (x,xs) := segments e.kind
  let parts := if d.actor == "黑猫" then (Segment.«空»,[]) else
    if d.actor == "教主" then (x,xs ++ x::xs) else (x,xs)
  let work := incidentJob e.key (if k == 0 then "首次" else "真实") actors parts
  let next := if d.actor == "仙人" && boards.contains (b.position d.actor) then EventOp.area work else .effect work
  return (({q with board} : Core).push [job (.incident next),job (.incident (.phenomenon (n+1) d.title)),job (.action .exitStep)],
    ms ++ [announce "事件" [d.title,"发生"],⟨["J"],"发生依据",record⟩])

def eventArea (c : Config) (b : Board) (a virtual : String) : String :=
  if boards.contains a then a else if !b.living a then "" else
  let z := b.position a
  if currentRole c b a == some "双胞胎" then direction z ["斜向移动"]
  else if a == "仙人" && virtual == "虚" then
    ([("医院","神社"),("神社","学校"),("学校","都市"),("都市","医院")].lookup z).getD z
  else z

def eventPart (c : Config) (p : Core) (code mode a virtual prev : String) (name : Segment) :
    List Part := Id.run do
  let b := p.board
  let z := eventArea c b a virtual
  let src := code ++ "/" ++ a
  let near := nearAt b a z
  let other := near.erase a
  let live := b.live
  let real := mode != "调用"
  let first := mode == "首次"
  let owner := if !real || ["BTX+.E4","LL.E5","MZ.E7","HSA.E10","WM.E9","AHR.E11"].contains code then p.leaderName else "J"
  let opts := options owner
  let req := fun (rs : List Request) => [({rs} : Part)]
  let lose := fun (v : Bool) => req (if v then [loss src] else [])
  let plot := fun t => (effective c b t).p
  let start := (p.origin c a).getD ""
  let wm := Job.mk "世界移动" []
  match name with
  | .«空» => return []
  | .«加二不安» => return opts live fun t => {rs := [add src t "不安" 2]}
  | .«他人密» => return opts (live.erase prev) fun t => {rs := [add src t "密"]}
  | .«他人友» => return opts (live.erase prev) fun t => {rs := [add src t "友" 2]}
  | .«减二友» => return opts live fun t => {rs := [sub src t "友" 2]}
  | .«自移» => return opts boards fun t => {moves := if b.living a then [⟨src,a,t⟩] else []}
  | .«实区密» => return req (if b.living a && boards.contains (b.position a) then [add src (b.position a) "密"] else [])
  | .«自杀» => return req [kill src a]
  | .«谋杀» | .«连续杀人» | .«冲动杀人» => return opts other fun t => {rs := [kill src t]}
  | .«送葬» => return opts live fun t => {rs := [kill src t]}
  | .«疯狂杀人» => return opts near fun t => {rs := [kill src t]}
  | .«远距离杀人» => return opts (live.filter (plot · >= 2)) fun t => {rs := [kill src t]}
  | .«医院事故» | .«恐怖袭击» => return req (hospital c b src (if name == .«医院事故» then "医院" else "都市") [(a,z)])
  | .«蝴蝶效应» => return near.flatMap fun t => ["友","不安","密"].map fun k =>
      {who := [owner],args := [t,k],rs := [add src t k]}
  | .«邪气污染» => return req [add src "神社" "密" 2]
  | .«希望之光» | .«隙间的阳光» => return opts live fun t => {rs := [add src t "希"]}
  | .«绝望之暗» => return opts live fun t => {rs := [add src t "绝"]}
  | .«伪装自杀» => return [{writes := [⟨"附着",[a]⟩,⟨"禁附着",[]⟩]}]
  | .«伪造事件» => return lose (boards.contains start && plot start >= 2)
  | .«暴乱» => return req ((live.filter fun t =>
      let l := if t == a then z else b.position t
      ["都市","学校"].contains l && plot l >= 1).map (kill src))
  | .«破局» => return opts (live ++ boards) fun t => {rs := [sub src t "密" 2]}
  | .«自白» =>
    let r := (currentRole c b a).getD ""
    if b.living a && r == "忍者" then return opts (c.roles.map Identity.name) (reveal a)
    return [reveal a r]
  | .«阴谋活动» | .«空想事件» =>
    -- G8 在选择分支时只检查首段的目标域。余段仍在执行时重新求域。
    let candidates : List (EventName × List String) := if name == .«阴谋活动» then
      [(.«连续杀人»,other),(.«失踪»,boards)]
    else [(.«冲动杀人»,other),(.«次元歪曲»,live),(.«遗失物»,near)]
    return (candidates.filter (fun row => !row.2.isEmpty)).map fun (x,_) =>
      let (first,rest) := segments x
      {who := [owner],args := [x.text],todo := first::rest}
  | .«前兆» => return opts near fun t => {rs := [add src t "不安"]}
  | .«可疑信件» => return near.flatMap fun t => boards.map fun dst =>
      {who := [owner],args := [t,dst],moves := [⟨src,t,dst⟩]}
  | .«禁移登记» =>
    let moved := (p.past "移动" "日").any fun xs => xs.take 2 == [src,prev] && xs.getLast? == some "true"
    return if moved && p.day < c.days then [{writes := [⟨"次日禁移",[prev,toString (p.day+1)]⟩]}] else []
  | .«封锁» => return if real && boards.contains z then
      [{messages := [announce "封锁" [z]],writes := [⟨"封锁",[z]⟩]}] else []
  | .«银色子弹» => return [{writes := [⟨"立即结束",[]⟩]}]
  | .«亵渎杀人» => return opts (other ++ boards.filter (· == z)) fun t =>
      {rs := [if boards.contains t then add src t "密" else kill src t]}
  | .«孤守» =>
    if other.isEmpty then return []
    return (guesses (boards.erase z) other.length).map fun ds =>
      {who := [owner],args := ds,moves := (other.zip ds).map (fun (t,dst) => ⟨src,t,dst⟩)}
  | .«群众死亡» => return req ((b.atArea a).map (kill src))
  | .«五尸» => return lose ((corpses c b a).length >= 5)
  | .«版图密» => return opts boards fun t => {rs := [add src t "密"]}
  | .«疯狂之夜» =>
    let num := (b.loc.filter (fun (t,_) => currentRole c b t == some "丧尸")).length +
      (if c.y == "HSA.R1" then (boards.map (b.count · "密")).sum else 0)
    return if num >= 6 then [{writes := [⟨"主死",[]⟩]}] else []
  | .«言灵诅咒» | .«诅咒活化» => return [{writes := [⟨"附着",[a]⟩]}]
  | .«发现» => return req [gain src]
  | .«廷达罗斯之嗅» => return [{writes := [⟨"廷达罗斯",[toString p.day]⟩]}]
  | .«灭绝之火» => return req (if first then loss src :: live.map (kill src) else [])
  | .«集体自杀» => return req (if plot a >= 1 then near.map (kill src) else [])
  | .«奇点» =>
    if b.meter.getD 0 % 2 == 0 && first then return lose true
    return [{writes := [wm],rs := if b.meter.getD 0 % 2 == 1 && plot start >= 1 then [loss src] else []}]
  | .«可移动世界» => return opts ["放弃","移动"] fun t => {writes := if t == "移动" then [wm] else []}
  | .«次元转换» => return [{writes := [wm]}]
  | .«歪曲» => return live.flatMap fun t => ["放弃","移动"].map fun x =>
      {who := [owner],args := [t,x],rs := [add src t "不安" 2],writes := if x == "移动" then [wm] else []}
  | .«三种» => return lose (b.variety a >= 3)
  | .«同区密» => return opts near fun t => {rs := [add src t "密"]}
  | .«遗言» => return [{rs := [kill src a],writes := [⟨"授牌",[]⟩]}]
  | .«代理» => return opts heroes fun _ => {}
  | .«代理死亡» => return options prev live fun t => {rs := [kill src t]}
  | .«骤变» => return req (if !boards.contains start then [] else if plot start >= 2 then [loss src] else [add src start "密" 2])

end Forward
