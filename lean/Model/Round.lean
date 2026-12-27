import Model.Actions
import Model.Optional
namespace Forward

def actionInstruction (s : State) (p : Core) (j : ActionOp) : Except String Live := do
  let b := p.board
  let c := s.config
  let n := s.log.length
  match j with
  | .openingForced => openingForced c p n
  | .openingMenu => return openingMenu c p n
  | .appear => return .auto fun _ => (appear c p,[])
  | .morning =>
    if c.m == "WM" && p.day == 1 && b.meter.getD 0 >= 1 then
      return .pick [p.leaderName] (.choice "放弃" []) (b.live.map fun a => .choice "感应" [a]) fun v =>
        match (ai v).2 with
        | [a] => (p.batch n "感应" [⟨"感应",.add (a,"友"),2⟩],[⟨[p.leaderName],"选择",[a]⟩])
        | _ => (p,[⟨[p.leaderName],"选择",["放弃"]⟩])
    return .auto fun _ => (p,[])
  | .startPlay => return .auto fun _ => ({p with phase := "2",stack := [job (.action (.place none))]},[])
  | .place index => placing c p (index.getD 0).val
  | .flip => return .auto fun _ => (revealCards p,[])
  | .directions => return .auto fun _ => (p.batch n "方向" [] (axes c b),[])
  | .cult =>
    let opts := cultChoices c b
    if opts == [[]] then return .auto fun _ => (p.push [job (.action (.increase [])),job (.action (.decrease []))],[])
    choose ["J"] (opts.map (.choice "禁密")) fun v =>
      let xs := (ai v).2
      (p.push [job (.action (.increase (ignores xs))),job (.action (.decrease (ignores xs)))],[⟨["J"],"选择",xs⟩])
  | .increase xs => return .auto fun _ => (p.batch n "增加" (counters c b xs false),[])
  | .decrease xs => return .auto fun _ => (p.batch n "减少" (counters c b xs true),[])
  | .collect =>
    let q ← collectCards p
    return .auto fun _ => (q,[])
  | .exitStep =>
    if p.phase == "9" then
      let (due,tasks) := takeDue ⟨p.loop,p.day,"日末"⟩ p.tasks
      if !due.isEmpty then
        let rs := due.filterMap fun t => if t.name == "主死" then some (loss t.name) else none
        return .auto fun _ => ((({p with tasks} : Core).push [job (.action .exitStep)]).batch n "到期" rs,[])
    if let some w := p.lock then return .auto fun _ => finish p w
    if !p.demands.isEmpty && p.phase != "轮末" then
      return .auto fun _ => ({p with phase := "轮末",stack := [job (.ending .loopEnd)]},[])
    return .auto fun _ => (p,[])

/-- 即时强制的参数已确定时直接冻结子批。需选择时保留控制帧，子批仍须独立提交。 -/
def immediate (s : State) (change : Change) : Change := Id.run do
  let (p,ms) := change
  let .run (.phase (.death args)) :: fs := p.stack | return change
  let .ok ⟨.auto run,_⟩ := deathsTogether s.config {p with stack := fs} s.log.length args | return change
  let (q,more) := run ()
  return (q,ms ++ more)

def roundInstruction (s : State) : Except String Live := do
  let f::fs := s.now.stack | throw "缺少续帧"
  let p := {s.now with stack := fs}
  match f with
  | .run (.ending op) => endingInstruction s.config p op
  | .run (.incident op) => incidentInstruction s p op
  | .run (.phase op) => phaseInstruction s p op
  | .run .optional => return optionalInstruction s p
  | .run (.corpse user a key) =>
    let harm := (p.board.dead.map fun t => (effective s.config p.board t).p).sum >= 3
    return .auto fun _ => (p.batch s.log.length "尸密" (if harm then [loss "魔笛手"] else []) [] [] [.normal [user,a,key]],[])
  | .run (.friend op) => friendlyInstruction s p op
  | .run (.action op) => actionInstruction s p op
  | .run (.post source) => return .auto fun _ => source.after s p
  | .completed a =>
    match (Frame.resume false (.completed a)).1 with
    | [.run (.post source)] => return .auto fun _ => source.after s p
    | _ => frames s.config p f (immediate s)
  | .submit _ | .tail _ | .resumeAt _ => frames s.config p f (immediate s)
end Forward
