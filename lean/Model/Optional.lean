import Model.FriendFlow
namespace Forward

def ordinary (c : Config) (p : Core) (user : String) : List Value := Id.run do
  let b := p.board
  let act := fun a k z args => Value.choice "能力" (a::k::z::args)
  let plot := fun t => (effective c b t).p
  let mut out := []
  if p.phase == "6" then
    let a := "御神木"
    if b.living a && !ignoresFriend c b a && p.times user a "移交" "日" == 0 then
      return (treeChoices b).map fun r => act a "移交" "" (a::r.args)
    return []
  if p.phase == "9" && c.m == "HSA" && p.times user "丧尸" "尸移" "日" == 0 then
    for z in boards do
      for t in corpses c b z do
        if (if t.contains '#' then c.y == "HSA.R1" else currentRole c b t == some "丧尸") then
          for d in adjacent z do out := act "丧尸" "尸移" z [t,d] :: out
  for k in c.selected do
    if p.phase == "5" then
      let n := p.times user k "密" "轮"
      let mut zs := []
      if n == 0 && ["FS.R6","BTX.R11","BTX+.R11","WM.R9"].contains k then zs := boards
      if n == 0 && ["MZ.R6","LL.R7"].contains k then
        zs := (b.live.filter (currentRole c b · == some "不安定因子")).map b.position
      if k == "HSA.R9" && n < 2 && p.times user k "密" "日" == 0 then
        zs := (b.live.filter (ignoresFriend c b)).map b.position
      for t in zs.eraseDups.filter boards.contains do out := act k "密" "" [t] :: out
    if p.phase == "9" && p.times user k "主死" "阶段" == 0 then
      if (k == "HSA.R3" && !(p.past "无目标" "日").isEmpty) ||
         (k == "AHR.R12" && b.meter.getD 0 >= 3) || (k == "LL.R2" && plot "神社" >= 2) ||
         (k == "LL.R4" && p.day == c.days && b.live.any fun a =>
           currentRole c b a == some "监视者" && b.total a <= 1) then out := act k "主死" "" [] :: out
  for a in b.live do
    let e := effective c b a
    let has := (skills c p a ((currentRole c b a).getD "")).contains
    let ok := fun k => p.times user a k "阶段" == 0
    for z in abilityOrigins b a do
      let near := nearAt b a z
      let other := near.erase a
      let use := fun k => act a k z
      if p.phase == "5" then
        if has "主谋" && ok "密" then
          for t in near ++ (if boards.contains z then [z] else []) do out := use "密" [t] :: out
        if has "偏执狂" && ok "偏执狂" then
          for k in ["密","不安"] do out := use "偏执狂" [a,k] :: out
        for t in near do
          if has "传谣人" && ok "不安" then out := use "不安" [t] :: out
          if has "布道者" && ok "友" then out := use "友" [t] :: out
          if has "魔术师" && p.times user a "移动" "轮" == 0 && (effective c b t).u >= 1 then
            for d in adjacent z do out := use "移动" [t,d] :: out
          if has "童谣" && p.times user a "童谣" "轮" == 0 then
            for k in ["友","不安"] do out := use "童谣" [t,k] :: out
        if has "叙述者" && b.meter.getD 0 >= 1 && ok "移交" then
          for t in other do
            for v in other.erase t do
              for k in kinds.filter (b.count t · > 0) do out := use "移交" [t,v,k] :: out
      if p.phase == "9" then
        if ok "杀害" then
          for t in near do
            if (has "忍者" && plot t >= 2) || has "梦魇" || ((has "杀手" || has "吸血鬼") &&
                currentRole c b t == some "关键人物" && plot t >= 2) then out := use "杀害" [t] :: out
        if has "魔笛手" && ok "尸密" then
          for t in b.dead.filter (b.position · == z) do out := use "尸密" [t] :: out
        if has "时间旅者" && p.day == c.days && e.f <= 2 && ok "失败" then out := use "失败" [] :: out
        if has "祭品" && e.p >= 2 && e.u >= 2 && ok "全死" then out := use "全死" [] :: out
        if ok "主死" && ((has "杀手" && e.p >= 4) || (has "求爱者" && e.p >= 1 && e.u >= 3) ||
           (has "吸血鬼" && (corpses c b ((p.origin c a).getD "")).length >= 2) ||
           (has "梦魇" && (b.dead.map plot).sum >= 3) ||
           (has "狼人" && (p.past "发生" "日").any (·.head? == some "HSA.E7")) ||
           (has "次元旅者" && p.day == c.days && b.variety a <= 2) ||
           (has "童谣" && b.variety a >= 4)) then out := use "主死" [] :: out
  return out.reverse

def useAbility (c : Config) (p : Core) (n : Nat) (user : String) (args : List String) : Change := Id.run do
  let a::k::z::xs := args | return (p,[])
  let t := xs.headD ""
  let d := xs[1]?.getD ""
  let part : Part := match k with
    | "友" | "密" | "不安" => {rs := [add a t k]}
    | "偏执狂" | "童谣" => {rs := [add a t d]}
    | "尸密" => {rs := [add a t "密"]}
    | "尸移" | "移动" =>
      if t.contains '#' then {rs := [⟨a,.transfer (z,"密") (d,"密"),1⟩]}
      else {moves := [⟨a,t,d⟩],writes := if t == a then [⟨"移动原点",[a,z]⟩] else []}
    | "移交" =>
      let kind := xs[2]?.getD ""
      {rs := [⟨a,.transfer (t,kind) (d,kind),1⟩]}
    | "杀害" => {rs := [kill a t]}
    | "失败" => {rs := [⟨a,.failure,1⟩]}
    | "主死" => {rs := [loss a]}
    | "全死" => {rs := loss a :: p.board.live.map (kill a)}
    | _ => {}
  let done := [Completion.normal [user,a,k]]
  let after := if k == "尸密" then [Program.corpse user a k] else []
  let (q,_) := p.submitParts c n a [part] after done
  return (q,[⟨[user],"选择",args⟩])

def optionalInstruction (s : State) (p : Core) : Live :=
  let c := s.config
  let who := if p.phase == "6" then p.leaderName else "J"
  let menu := ordinary c p who ++ (if p.phase == "9" then [] else friendly c p who)
  .pick [who] (.choice "结束" []) menu fun v =>
    let (name,args) := ai v
    let q := p.push [job (.action .exitStep),job .optional]
    if name == "友好" then declareUse c q who args
    else if name == "能力" then useAbility c q s.log.length who args
    else
      let next := if p.phase == "5" then
          let q := ({p with phase := "6",stack := [job (.phase .forced),job (.action .exitStep),job .optional]} : Core).checkLock c
          if q.lock.isSome then {q with stack := [job (.action .exitStep)]} else q
        else if p.phase == "6" then {p with phase := "7",stack := [job (.incident .event),job (.incident .endEvent)]}
        else closeDay c p s.log.length
      (next,[⟨[who],"选择",["结束"]⟩])
end Forward
