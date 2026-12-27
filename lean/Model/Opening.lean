import Model.Control
namespace Forward

def seats : List Seat := [.author,.hero 0,.hero 1,.hero 2]

def startingCards (c : Config) (owner : Seat) : List Card :=
  Tables.actions.flatMap fun a =>
    if (a.availability == "基础" || (c.m == "AHR" && a.availability == "AHR")) &&
       a.key.startsWith (if owner == .author then "J." else "H.") then
      (List.range a.copies).map fun i => Card.mk owner (a.key.drop 2) (i+1) (Nat.zero_lt_succ _)
    else []

def grants (c : Config) (p : Core) (legacy : Bool) : Bool × Bool :=
  let beyond := ["BTX+.R13","AHR.R11","LL.R12"].any c.x.contains
  let fragment := fun a => currentRole c p.board a == some "因果残片"
  let hope := legacy || (beyond && p.loop == c.loops) || p.prev.any fun b =>
    p.board.live.any fun a =>
      (fragment a && b.living a && (effective c b a).f >= 2) ||
      (currentRole c p.board a == some "叙述者" && b.meter.getD 0 >= 3)
  let despair := (beyond && p.loop % 2 == 0) || (c.m == "AHR" && p.loop == 1) ||
    p.prev.any fun b => p.board.live.any fun a => fragment a && b.dead.contains a
  (hope,despair)

def deal (c : Config) (p : Core) (legacy : Bool) : Change := Id.run do
  let (h,d) := grants c p legacy
  let mut zones := p.board.zones.filterMap fun (a,z) =>
    if ["希望+1","绝望+1"].contains a.kind then
      some (a,if z == .excluded then Zone.excluded else Zone.stock)
    else none
  let mut messages : List Message := []
  for i in seats.rotateLeft 1 do
    let cards := startingCards c i
    zones := zones ++ cards.map (·,Zone.hand)
    if (if i == .author then d else h) then
      let k := if i == .author then "绝望+1" else "希望+1"
      let n := (zones.filter (fun (a,_) => a.owner == i && a.kind == k)).length
      zones := (⟨i,k,n+1,Nat.zero_lt_succ _⟩,.hand)::zones
      messages := announce "授予" [i.name,k,"1"] :: messages
    let hand := zones.filterMap fun (a,z) => if i == a.owner && z == .hand then some [a.kind,toString a.serial] else none
    messages := messages ++ [⟨[i.name],"手牌",hand.flatten⟩]
  return ({p with board := {p.board with zones}},messages)

def restore (c : Config) (p : Core) : Change :=
  let ready := c.names.filter fun a => a != "转校生" && (a != "神灵" || p.loop >= c.extra.loop.getD 1)
  let loc := ready.filterMap fun a => (p.origin c a).map (a,·)
  let seed := clearBoard c
  let board := {seed with loc, zones := p.board.zones, ex := p.board.ex.map (fun (n,_) => (n,"库存")), meter := if c.m == "WM" then p.board.meter else seed.meter, roles := if c.names.contains "临时工" then [("临时工",Config.common)] else []}
  let (granted,tasks) := takeDue ⟨p.loop,1,"发牌"⟩ p.tasks
  let q := {p with phase := "轮初",pc := .active,day := 1,board,limits := {},demands := [], tasks := tasks.filter (·.due.loop >= p.loop),stack := [job (.action .openingForced),job (.action .exitStep),job (.action .openingMenu)]}
  let y2 := if c.x.contains "WM.R11" && board.meter.getD 0 >= 2 then [Job.mk "替换Y" c.extra.y2.toList] else []
  deal c (q.record (y2 ++ ready.map (fun a => Job.mk "登场" [a]))) (!granted.isEmpty)

def openingRequests (c : Config) (p : Core) : List Request := Id.run do
  let mut rs : List Request := []
  for a in p.board.live do
    if a == "黑猫" then rs := ⟨a,.add ("神社","密"),1⟩ :: rs
    if currentRole c p.board a == some "亲友" && (p.past "揭示" "局").contains [a,"亲友"] then
      rs := ⟨a,.add (a,"友"),1⟩ :: rs
    if let some b := p.prev then
      if ["BTX.R6","BTX+.R6"].any c.x.contains && (effective c b a).f > 0 then
        rs := ⟨"因果线",.add (a,"不安"),2⟩ :: rs
  if c.x.contains "MC.R12" && p.prev.any (·.meter.getD 0 <= 2) then rs := ⟨"MC.R12",.meterUp,1⟩ :: rs
  return rs

def openingForced (c : Config) (p : Core) (n : Nat) : Except String Live :=
  let sources := ["MZ.R1","MZ.R11"].filter c.selected.contains
  let choices := sources.flatMap fun r => p.board.live.filterMap fun a =>
    if p.prev.any (·.dead.contains a) then some [r,a] else none
  let scholar := if p.board.living "学者" then [["友"],["不安"],["密"]] else [[]]
  let domain := scholar.flatMap fun k => (if choices.isEmpty then [[]] else choices).map (k ++ ·)
  let run := fun xs =>
    let (marks,other) := (xs : List String).splitAt (if p.board.living "学者" then 1 else 0)
    let rs := openingRequests c p ++ marks.map (fun k => Request.mk "学者" (.add ("学者",k)) 1)
    let writes := match other with | [_,a] => [Job.mk "附着" [a]] | _ => []
    (p.batch n "轮初" rs (writes := writes), if xs.isEmpty then [] else [Message.mk ["J"] "选择" xs])
  if domain == [[]] then .ok (.auto (fun _ => run []))
  else choose ["J"] (domain.map (.choice "轮初强制")) fun v => run (ai v).2

def openingMenu (c : Config) (p : Core) (n : Nat) : Live :=
  let opts := [("HSA.R3","鬼魂"),("HSA.R12","魔女")].flatMap fun (k,r) =>
    if !c.selected.contains k || (p.past "轮初完成").contains [k] then [] else
    boards.filterMap fun z =>
      if p.board.live.any (fun a => currentRole c p.board a == some r && p.origin c a == some z)
      then some (Value.choice k [z]) else none
  .pick ["J"] (.choice "结束" []) opts fun v =>
    match ai v with
    | (k,[z]) =>
      let q := p.push [job (.action .exitStep),job (.action .openingMenu)]
      (q.batch n k [] [] [] [.opening k] [] [⟨"附着",[z]⟩],[⟨["J"],"选择",[k,z]⟩])
    | _ => ({p with phase := "1",stack := [job (.action .appear),job (.action .morning),job (.action .startPlay)]},[⟨["J"],"选择",["结束"]⟩])

def appear (c : Config) (p : Core) : Core :=
  let add : List Key := (if c.extra.day == some p.day then [("转校生","学校")] else []) ++
    (if p.board.dead.contains "临时工" && p.board.position "临时工？" == "候场" then [("临时工？","都市")] else [])
  let q := {p with board := {p.board with loc := add ++ p.board.loc}}
  q.record (add.map fun pair => Job.mk "登场" [pair.1])

end Forward
