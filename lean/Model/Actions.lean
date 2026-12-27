import Model.Opening
namespace Forward

def combinations {α : Type} : Nat → List α → List (List α)
  | 0,_ => [[]]
  | _+1,[] => []
  | k+1,x::xs => (combinations k xs).map (x::·) ++ combinations (k+1) xs

def injections : Nat → List String → List (List String)
  | 0,_ => [[]]
  | k+1,xs => xs.flatMap fun z => (injections k (xs.erase z)).map (z::·)

def targets (c : Config) (p : Core) (owner : Seat) :=
  let b := p.board
  let busy := b.zones.filterMap fun (card,z) => match z with
    | .hidden t => if card.owner != .author then some t else none
    | _ => none
  (boards ++ b.live).filter fun a =>
    a != "幻想" && if owner == .author then
      !(currentRole c b a).any (["狼人","预言家"].contains ·)
    else !busy.contains a && ((p.past "禁附着").isEmpty || !b.ex.any (·.2 == a))

def placed (allowed : List String) (p : Core) (owner : Seat) (i : Nat) (v : Value) : Change :=
  let items : List (String × Nat × String) := match v with | .play cs zs => (cs.zip zs).map (fun entry => (entry.1.1,entry.1.2,entry.2)) | _ => []
  let zones := p.board.zones.map fun (card,old) =>
    let whereAt := items.find? fun (k,n,_) => owner == card.owner && k == card.kind && n == card.serial
    (card,(whereAt.map fun (_,_,z) => Zone.hidden z).getD old)
  let placedAt := p.board.placedAt ++ items.filterMap fun (k,n,_) =>
    (zones.find? fun (a,_) => a.owner == owner && a.kind == k && a.serial == n).map (·.1,allowed)
  let j := if owner == .author then 0 else i + 1
  let fs := if hj : j < 3 then [job (.action (.place (some ⟨j,hj⟩)))] else [job (.action .flip),job (.action .directions),job (.action .cult),job (.action .collect)]
  let q := {p with board := {p.board with zones,placedAt},phase := if j < 3 then "3" else "4",stack := fs}
  (q,[⟨[owner.name],"暗置",items.flatMap fun (k,n,z) => [k,toString n,z]⟩])

def placing (c : Config) (p : Core) (i : Nat) : Except String Live :=
  let owner := if p.phase == "2" then Seat.author else Seat.hero ⟨((p.leader.getD 0).val + i) % 3,Nat.mod_lt _ (by decide)⟩
  let size := if owner == .author && !(p.past "密钥").contains [toString p.day] then 3 else 1
  let hand := p.board.zones.filterMap fun (card,z) => if card.owner == owner && z == .hand then some card else none
  let allowed := targets c p owner
  let positions := injections size allowed
  let hands := (combinations size hand).map fun cards => cards.map fun a => (a.kind,a.serial)
  if h : hands ≠ [] ∧ positions ≠ [] then .ok (.grid [owner.name] hands positions h (placed allowed p owner i))
  else .error "放置域为空"

def revealCards (p : Core) : Core :=
  let zones := p.board.zones.map fun (card,z) =>
    (card,match z with | .hidden t => Zone.revealed t | _ => z)
  {p with board := {p.board with zones}}

def Board.faces (b : Board) :=
  b.zones.filterMap fun (card,z) => match z with | .revealed t => some (card.kind,t) | _ => none

def Board.affected (b : Board) (a : String) :=
  b.faces.filter fun (_,z) => z == a || (a == "幻想" && z == b.position a)

def axes (c : Config) (b : Board) : List Move :=
  b.live.filterMap fun a =>
    let cards := (b.affected a).map Prod.fst
    let z := direction (b.position a) cards
    if cards.contains "禁止移动" || (c.x.contains "MZ.R7" && cards.contains "禁止友好") ||
        !boards.contains z || !["横向移动","竖向移动","斜向移动"].any cards.contains then none
    else some ⟨"G6",a,z⟩

def allSubsets : List String → List (List String)
  | [] => [[]]
  | x::xs => let rest := allSubsets xs; rest ++ rest.map (x::·)

def cultChoices (c : Config) (b : Board) : List (List String) :=
  let cult := b.live.filter (fun a => currentRole c b a == some "邪教徒")
  let bans := (b.faces.filter (·.1 == "禁止密谋")).map Prod.snd
  cult.foldl (fun choices a =>
    let origins := (b.position a :: (if a == "大人物" then b.territory.toList else [])).eraseDups
    let options := [a,"放弃"] :: origins.flatMap fun z =>
      let keys := bans.filter ((z :: b.atArea z).contains ·)
      (allSubsets keys).tail.map fun ks => a :: z :: ks
    choices.flatMap fun xs => options.map fun opt => xs ++ opt ++ [";"]) [[]]

def ignores (xs : List String) : List String :=
  (xs.foldl (fun (acc : Nat × List String) x =>
    if x == ";" then (0, acc.2) else (acc.1 + 1,if acc.1 < 2 then acc.2 else x::acc.2)) (0,[])).2

def counters (c : Config) (b : Board) (ignored : List String) (decrease : Bool) : List Request :=
  let faces := b.faces.map Prod.fst
  let single := faces.count "禁止密谋" == 1 || (c.m == "WM" && b.meter.getD 0 >= 3)
  (b.live ++ boards).flatMap fun a =>
    let cards := b.affected a
    let traveler := (currentRole c b a).any (["时间旅者","次元旅者"].contains ·)
    let bf := cards.any (fun (k,z) => k == "禁止友好" && (!traveler || z != a))
    let bu := cards.any (·.1 == "禁止不安")
    let bp := single && cards.any (fun (k,z) => k == "禁止密谋" && !ignored.contains z)
    cards.filterMap fun (name,_) =>
      let k := if name == "希望+1" && faces.count "希望+1" >= 2 then "友好+1" else name
      let token := match k.dropRight 2 with
        | "友好" => "友" | "不安" => "不安" | "密谋" => "密" | "希望" => "希" | "绝望" => "绝" | _ => ""
      if token.isEmpty || (boards.contains a && token != "密") || (decrease != (k == "不安-1")) ||
          (bf && token == "友") || (bu && token == "不安") || (bp && token == "密") then none
      else some ⟨"G6", if decrease then .remove (a,token) else .add (a,token),if k.endsWith "2" then 2 else 1⟩

def collectCards (p : Core) : Except String Core := do
  let k := (p.board.faces.map Prod.fst).count "希望+1"
  let zones ← p.board.zones.mapM fun (a,z) => do
    let some w := recover k a z | throw "行动牌无来源"
    return (a,w)
  return {p with phase := "5",board := {p.board with zones,placedAt := []},stack := [job (.phase .forced),job (.action .exitStep),job .optional]}

end Forward
