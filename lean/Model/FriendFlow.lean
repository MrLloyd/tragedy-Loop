import Model.Friendly
namespace Forward

def refusal (c : Config) (p : Core) (user a : String) (inner : Bool) : List Bool :=
  if inner || user == "J" || ["护士","局外人","模仿犯"].contains a || !ignoresFriend c p.board a then [false]
  else if (traits c p.board a).contains "必定无视友好" then [true] else [false,true]

def accepted (c : Config) (p : Core) (_n : Nat) (u : Use) (no : Bool) : Change :=
  let a := u.actor
  let args := u.args.tail
  if no then
    let q := p.record [⟨"拒绝",args⟩]
    let next := if c.m != "WM" then q else
      let meter := meterAfter p.board (bag [gain a])
      let z := {q with board := {q.board with meter}}
      z.record [⟨"槽上升",[toString (p.board.meter.getD 0),toString (meter.getD 0)]⟩]
    (next,[announce "拒绝" [a]])
  else
    let q := (if c.m == "LL" then p.record [⟨"沟通",[a]⟩] else p).checkLock c
    (if q.lock.isSome then {q with stack := [job (.action .exitStep)]} else q.push [job (.friend (.use u))],[])

def completedUse (c : Config) (p : Core) (n : Nat) (user a i later : String) (args : List String) : Change := Id.run do
  let b := p.board
  let once := ((abilities a)[i.toNat?.getD 1-1]?.getD (0,false)).2
  let world := Job.mk "世界移动" []
  let q := if c.m == "AHR" && once then p.write c n world else p
  if !b.living a then return (q,[])
  let r := (currentRole c b a).getD ""
  let first := p.times user a r "轮" == 0
  let used := Job.mk "完成" [user,a,r]
  if r == "提线木偶" && b.variety a >= 2 then return ((q.write c n world).batch n r [kill r a],[])
  if r == "爱丽丝" && b.meter.getD 0 >= 1 && first then
    return ((q.record [used]).batch n r (((b.atArea (b.position a)).erase a).map fun t => add r t "希"),[])
  if r == "童谣" then
    return (q.batch n r (((publicTargets c a i later args).filter b.living).map (kill r)),[])
  if r == "网络名流" && first then
    let friends := (b.live.erase a).filter fun t => p.origin c t == p.origin c a
    return ((q.record [used]).batch n r (friends.flatMap fun t => [add r t "友",add r t "不安"]),[])
  if r == "巫师" || r == "密钥" then
    return ((q.write c n ⟨"揭示",[a,r]⟩).push (if r == "巫师" then [job (.friend .wizard)] else []),[announce "揭示" [a,r]])
  return (q,[])

def Completion.after (source : Completion) (s : State) (p : Core) : Change :=
  match source with
  | .use u => completedUse s.config p s.log.length u.user u.actor u.index u.later u.params
  | .event _ a b =>
    let rs := [a,b].filterMap fun t =>
      if currentRole s.config p.board t == some "愚者" then some (sub t t "不安" (p.board.count t "不安")) else none
    (if rs.isEmpty then p else p.batch s.log.length "触发" rs,[])
  | .opening _ | .normal _ => (p,[])

def Use.done (u : Use) := [Completion.normal [u.user,u.actor,u.index],.use u]

def friendlyInstruction (s : State) (p : Core) (j : FriendOp) : Except String Live := do
  let c := s.config
  let n := s.log.length
  let b := p.board
  match j with
  | .refuse inner u =>
    let act := accepted c p n u
    let opts := refusal c p u.user u.actor inner
    if let [no] := opts then return .auto fun _ => act no
    return .pick ["J"] (.choice "接受" []) [.choice "拒绝" []] fun v =>
      let (q,msgs) := act ((ai v).1 == "拒绝")
      (q,⟨["J"],"选择",[(ai v).1]⟩::msgs)
  | .use u =>
    let part := friendlyPart c p u.user u.actor u.index u.later u.params
    let q := {p with limits := {p.limits with hermit := u.actor == "仙人"}}
    let tail := match part.follow with
      | none => []
      | some op => [Program.friend (.next op),.friend (.finishUse n u)]
    return .auto fun _ => q.submitParts c n u.actor [part] tail u.done
  | .finishUse start u =>
    let old := ((s.log[start-1]?).map (·.after.records.length)).getD 0
    let cut := (p.records.drop old).any (fun (_,r) => r.name == "中断")
    return .auto fun _ => (if cut then p else p.batch n "友好尾" [] [] [] u.done,[])
  | .next (.delegate user a index) =>
    choose [user] (friendly c p user [a,index]) fun v => declareUse c p user (ai v).2 true
  | .next (.invoke title) => return .auto fun _ => (p.push (callIncident c title),[])
  | .next (.revive user t) =>
    let xs := corpses c b (b.position "仙人")
    let act := fun x => p.batch n "仙人" (reviving c "仙人" x)
    if xs.contains t then return .auto fun _ => (act t,[])
    if xs.isEmpty then return .auto fun _ => (p,[])
    choose [user] (xs.map fun a => .choice "复活" [a]) fun v =>
      (act ((ai v).2.headD ""),[⟨[user],"选择",(ai v).2⟩])
  | .next (.meter t) => return .auto fun _ =>
      (p.batch n "学者" [⟨"学者",if t == "-1" then .meterDown else .meterUp,1⟩],[])
  | .wizard =>
    return .pick [p.leaderName] (.choice "放弃" []) [.choice "加槽" []] fun v =>
      (if (ai v).1 == "加槽" then p.batch n "巫师" [gain "巫师"] else p,[⟨[p.leaderName],"选择",[(ai v).1]⟩])
  | .next (.publish t) =>
    choose ["J"] ((c.x.erase t).map fun x => .choice "公开X" [x]) fun v =>
      (p,[announce "公开X" ((ai v).2.map (xTitle c))])
  | .next (.ninja t) =>
    choose ["J"] (((c.roles.map Identity.name).erase "平民").map fun x => .choice "揭示" [x]) fun v =>
      let args := t::(ai v).2
      (p.record [⟨"揭示",args⟩],[announce "揭示" args])
  | .next (.transfer user t) =>
    let opts := (b.ex.filter (·.2 == t)).flatMap fun (id,_) =>
      (((b.atArea (b.position t)).erase t).erase "UP主").map fun a => Value.choice "转附" [toString id,a]
    return .pick [user] (.choice "放弃" []) opts fun v =>
      (if (ai v).1 == "放弃" then p else p.write c n ⟨"移交EX",(ai v).2⟩,[⟨[user],"选择",(ai v).2⟩])
end Forward
