import Model.Incidents
namespace Forward

def zipParts : List Segment → List Segment → List SegmentPair
  | [],ys => ys.map (fun y => ⟨.«空»,some y⟩)
  | xs,[] => xs.map (fun x => ⟨x,some .«空»⟩)
  | x::xs,y::ys => ⟨x,some y⟩ :: zipParts xs ys

def EffectPlan.resume (plan : EffectPlan) (prev prev2 : String) : List SegmentPair → List Program
  | [] => []
  | part::rest => [.incident (.effect {plan with prev,prev2,part,rest})]

/-- 同区孤守按卡选目的地，但保留两份来源。 -/
def sharedMoves (left right : String) (xs ys : List String) (dest : String → String) :=
  xs.map (fun t => Move.mk left t (dest t)) ++ ys.map (fun t => Move.mk right t (dest t))

def effectInstruction (c : Config) (p : Core) (n : Nat) (plan : EffectPlan) : Except String Live := do
  let ⟨code,mode,virtual,a,b,prev,prev2,part,rest⟩ := plan
  let x := part.left
  let y := part.right.getD x
  if x == .«孤守» && (b == "" || (y == .«孤守» && eventArea c p.board a virtual == eventArea c p.board b virtual)) then
    let z := eventArea c p.board a virtual
    let xs := (nearAt p.board a z).erase a
    let ys := if b == "" then [] else (nearAt p.board b z).erase b
    let others := (xs ++ ys).eraseDups
    if !others.isEmpty then
      let owner := if mode == "调用" then p.leaderName else "J"
      return .power [owner] "孤守" (boards.erase z) others.length (Or.inr (by
        simp [boards,List.erase]; split <;> simp)) fun ds =>
        let dest := fun t => (ds[others.idxOf t]?).getD z
        let moves := sharedMoves (code ++ "/" ++ a) (code ++ "/" ++ b) xs ys dest
        let msgs := [xs,ys].filterMap fun ts =>
          if ts.isEmpty then none else some (Message.mk [owner] "选择" (ts.map dest))
        let tail := plan.resume "" "" rest
        let done := if mode == "调用" then [] else [Completion.event code a b]
        (p.batch n code [] moves tail done,msgs)
  let xs := eventPart c p code mode a virtual prev x
  let ys := if b == "" then [] else eventPart c p code mode b virtual prev2 y
  joint "事件参数" [xs,ys] fun selected =>
    let one := selected.headD default
    let two := selected[1]?.getD default
    let calls := if b == "" then one.todo.map (⟨·,none⟩) else zipParts one.todo two.todo
    let more := calls ++ rest
    let tail := plan.resume (one.args.headD "") (two.args.headD "") more
    let done := if mode == "调用" then [] else [Completion.event code a b]
    p.submitParts c n code selected tail done

def callIncident (c : Config) (title : String) : List Frame :=
  match c.events.find? (·.name == title) with
  | none => []
  | some e => [job (.incident (.effect (incidentJob e.key "调用" [if (crowd e.key).isSome then "都市" else "AI"] (segments e.kind))))]

def incidentInstruction (s : State) (p : Core) (j : EventOp) : Except String Live := do
  let c := s.config
  let b := p.board
  let n := s.log.length
  match j with
  | .event =>
    let some d := c.calendar.find? (·.day == p.day) | return .auto fun _ => (p,[])
    let some e := c.events.find? (·.key == d.event) | throw "无事件"
    if b.meter == some 0 && b.living "大人物" && currentRole c b "大人物" == some "侦探" then
      choose ["J"] ((abilityOrigins b "大人物").map Value.area) fun v =>
        occurrence c p n d e (match v with | .area z => z | _ => "")
    else return .auto fun _ => occurrence c p n d e ""
  | .area plan =>
    return .pick ["J"] (.choice "实" []) [.choice "虚" []] fun v =>
      (p.push [job (.incident (.effect {plan with virtual := (ai v).1}))],[⟨["J"],"选择",[(ai v).1]⟩])
  | .effect plan => effectInstruction c p n plan
  | .phenomenon start title =>
    -- G8 的 χ 只读公开差分与新增结束要求。封锁公告可以重复，封锁集合已在盘面中。
    let changed := (s.log.drop start).any fun e =>
      e.messages.any (fun m => ["盘面","主人公死亡","失败"].contains m.kind)
    let complete := !(p.past "事件完成" "日").isEmpty
    return .auto fun _ => (p,if !changed && complete then [announce "无现象" [title]] else [])
  | .endEvent =>
    let (due,tasks) := takeDue ⟨p.loop,p.day,"事件尾"⟩ p.tasks
    let ended := due.any (·.name == "立即结束")
    let demands := if ended then "立即结束" :: p.demands else p.demands
    let q := {p with tasks, demands, stack := [job (.action .exitStep),job (.incident .toRotation)]}
    let later := (p.past "廷达罗斯").any fun a => (a.headD "").toNat?.any (· < p.day)
    let rs := if later && !(p.past "发生" "日").isEmpty then [loss "WM.E5"] else []
    return .auto fun _ => (q.batch n "事件尾" rs,[])
  | .toRotation => return .auto fun _ => ({p with phase := "8",stack := [job (.phase .rotate)]},[])
end Forward
