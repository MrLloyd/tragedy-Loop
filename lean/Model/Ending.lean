import Model.Opening
namespace Forward

def Core.occurred (p : Core) (code : String) :=
  (p.past "发生").any fun xs => xs.head? == some code

def fails (c : Config) (p : Core) (code : String) : Bool :=
  let b := p.board
  let x := b.meter.getD 0
  let plot := fun a => (effective c b a).p
  let origin := fun r => c.roster.any fun a =>
    c.originalRole a == some ⟨r,none⟩ && (p.origin c a.name).any fun z => boards.contains z && plot z >= 2
  let keyed := fun a r => currentRole c b a == some r && plot a >= 2
  let bodies := b.dead.filter (b.position · != "移除")
  match code with
  | "FS.R1" => origin "主谋"
  | "FS.R2" => plot "学校" >= 2
  | "BTX.R1" | "BTX+.R1" | "LL.R1" => b.live.any (keyed · "关键人物")
  | "BTX.R2" | "BTX+.R2" | "WM.R2" | "LL.R3" => origin "魔女"
  | "BTX.R3" | "BTX+.R3" => c.events.any (fun e => e.name == "蝴蝶效应" && p.occurred e.key)
  | "BTX.R4" | "BTX+.R4" | "MZ.R4" => plot "神社" >= 2
  | "MZ.R2" => (b.live ++ bodies).any (keyed · "忍者")
  | "MZ.R3" => (p.past "揭示").any fun xs => xs[1]?.any (["主谋","不安定因子","魔术师"].contains ·)
  | "MZ.R8" => b.live.length <= 6
  | "MC.R1" => x >= 3
  | "MC.R2" => x <= 1
  | "MC.R5" => plot "学校" >= p.loop - 1
  | "MC.R10" => (b.live.map fun a => (effective c b a).u).sum >= 12
  | "WM.R1" => (b.live.filter (plot · >= 1)).length >= 5
  | "WM.R3" => bodies.length >= x
  | "WM.R4" => plot "神社" >= x
  | "WM.R5" => !(p.past "槽上升").isEmpty
  | "AHR.R1" => p.occurred "AHR.E9" || p.occurred "AHR.E10"
  | "AHR.R3" => c.roster.any fun a => a.name != "模仿犯" && a.role == some ⟨"强迫症",none⟩ &&
    (c.slotSource a).contains ("AHR.R3",1) && (b.live ++ bodies).contains a.name && plot a.name + x >= 3
  | "AHR.R4" => x % 2 == 0
  | "AHR.R5" => bodies.length >= min p.loop 3
  | "LL.R4" => p.occurred "LL.E10" || p.occurred "LL.E2"
  | _ => false

def loopEnd (c : Config) (p : Core) : Change :=
  let y := ((p.past "替换Y").flatten.head?).getD c.y
  let reasons := (y :: c.x).filter (fails c p)
  let friends := p.board.dead.filter (currentRole c p.board · == some "亲友")
  let dead := p.board.dead.filter fun a => (currentRole c p.board a).any (["亲友","巫师","爱丽丝"].contains ·)
  let why := reasons ++ dead.map fun a => a ++ "/" ++ (currentRole c p.board a).getD ""
  let q := p.record (friends.map fun a => Job.mk "揭示" [a,"亲友"])
  let msgs := friends.map (fun a => announce "揭示" [a,"亲友"])
  let next := {q with stack := [job (.ending .reward),job (.ending .snapshot),job (.ending .branch)]}
  if why.isEmpty then (next,msgs) else
    let extra := if p.demands.contains "失败" then [] else [announce "失败" []]
    ({next with demands := ("失败" :: p.demands).eraseDups}.record [⟨"轮末失败",why⟩],msgs ++ extra ++ [⟨["J"],"轮末失败依据",why⟩])

def letterSeat (p : Core) (u : String) :=
  (p.letters.map LetterOrder.letters).bind fun letters => heroes[letters.idxOf u]?

def branch (c : Config) (p : Core) : Change := Id.run do
  if let some w := p.lock then return finish p w
  let eligible := heroes.filter (!(p.traitors c).contains ·)
  if !p.demands.any (["主人公死亡","失败"].contains ·) then return finish p eligible
  if p.loop < c.loops && !(c.m == "WM" && p.board.meter.getD 0 >= 4) then
    let q := {p with loop := p.loop+1, phase := "商议", pc := if c.names.contains "手下" then .henchman else .discuss}
    return (q,[])
  if c.d == some 0 then return finish p ["J"]
  let q := {p with eligible,phase := "决战准备",pc := .prepare}
  if c.m == "LL" && (letterSeat p "C").any (!eligible.contains ·) then
    return ({q with pc := .active,phase := "C推理",stack := [job (.ending .deduction)]},[])
  return (q,[])

def endingInstruction (c : Config) (p : Core) (j : EndOp) : Except String Live := do
  match j with
  | .loopEnd => return .auto fun _ => loopEnd c p
  | .reward =>
    if c.m != "WM" || p.board.meter.getD 0 < 2 then return .auto fun _ => (p,[])
    return .pick heroes (.choice "放弃" []) [.choice "获得" []] fun v =>
      let x := (c.rules.find? (fun r => some r.key == c.x.head?)).map Rule.name
      let msgs := if (ai v).1 == "获得" then [Message.mk heroes "X" x.toList] else []
      (p,⟨heroes,"选择",[(ai v).1]⟩::msgs)
  | .snapshot => return .auto fun _ => ({p with prev := some p.board},[])
  | .branch => return .auto fun _ => branch c p
  | .deduction =>
    let some who := letterSeat p "C" | throw "无 C 分配"
    let calendar := c.calendar.mergeSort (fun a b => a.day <= b.day)
    if h : ¬(calendar.length = 0 ∨ c.names ≠ []) then throw "推理域为空" else
     return .power [who] "推理" c.names calendar.length (Decidable.of_not_not h) fun answer =>
      let ok := answer == calendar.map Day.actor
      let (q,ms) := if ok then finish p [who] else ({p with pc := .prepare,phase := "决战准备"},[])
      (q,[announce "C推理" (who::answer),announce "整组判定" [if ok then "正确" else "错误"]] ++ ms)
end Forward
