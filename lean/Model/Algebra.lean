import Model.Base
import Model.Movement
namespace Forward

structure Clause where
  key : String
  priority : Fin 6
  allowed : List String
  active : Bool := true
  exception : Bool := false

/-- 每次只查一个命题。0 至 5 对应 G1 优先数 1 至 6。 -/
def resolve (cs : List Clause) (key : String) : Except String (Option (List String)) := do
  let mut current : Option (List String) := none
  for i in [:6] do
    let layer := cs.filter fun c => c.active && c.priority.val == i && c.key == key &&
      current.all fun xs => xs.any c.allowed.contains
    let selected := if layer.any (·.exception) then layer.filter (·.exception) else layer
    if let a::rest := selected then
      let keep := a.allowed.eraseDups.filter fun v => current.all (·.contains v) && rest.all (·.allowed.contains v)
      if keep.isEmpty then throw key
      current := some (keep.mergeSort (· <= ·))
  return current

def kinds := ["友","不安","密","护","希","绝"]

def Board.count (b : Board) (a k : String) : Nat :=
  (b.tokens.lookup (a,k)).getD 0

def Board.living (b : Board) (a : String) : Bool :=
  ("远方" :: boards).contains (b.position a) && !b.dead.contains a

def Board.live (b : Board) : List String := (b.loc.map Prod.fst).filter b.living

def Board.atArea (b : Board) (z : String) :=
  b.live.filter (fun a => b.position a == z)

def Board.total (b : Board) (a : String) := (kinds.map (b.count a)).sum
def Board.variety (b : Board) (a : String) := (kinds.filter (fun k => b.count a k > 0)).length

structure Effective where
  f : Nat
  u : Nat
  p : Nat
  deriving DecidableEq, Repr

def effective (c : Config) (b : Board) (a : String) : Effective :=
  let n := b.count a
  let crowd := if c.y == "LL.R2" && boards.contains a then b.atArea a else []
  let plus := (crowd.map (b.count · "绝")).sum
  let minus := (crowd.map (b.count · "希")).sum
  ⟨n "友" + n "希", n "不安" + n "绝", n "密" + plus + n "绝" - (n "希" + minus)⟩

def currentRole (c : Config) (b : Board) (a : String) : Option String := do
  let r ← roleAt c b a
  let inner := b.meter.getD 0 % 2 == 1
  let raw := if inner then r.back.getD r.front else r.front
  if c.y == "MZ.R1" && b.ex.any (·.2 == a) then return "关键人物"
  if b.living a then
    if raw == "平民" && ["BTX.R8","BTX+.R8"].any c.x.contains && (effective c b a).u >= 3 then return "杀人狂"
    if c.x.contains "AHR.R10" && inner && ["平民","因果残片"].contains raw && b.variety a >= 2 then return "杀人狂"
  if c.y == "HSA.R1" && b.dead.contains a && ["平民","胆小鬼","纸老虎"].contains raw then return "丧尸"
  return raw

def traits (c : Config) (b : Board) (a : String) : List String := Id.run do
  let some name := currentRole c b a | return []
  let mut flags := ((c.roles.find? (·.name == name)).map Identity.traits).getD []
  if name == "纸老虎" && (effective c b a).u >= 2 then flags := "必定无视友好" :: flags.erase "不死"
  if name == "密钥" && c.x.contains "LL.R9" then flags := "无视友好" :: flags
  if b.count a "绝" > 0 then flags := "必定无视友好" :: flags
  let ignores := fun (f : String) => f.endsWith "无视友好"
  if c.x.contains "AHR.R6" && flags.any ignores then flags := "傀儡无视友好" :: flags.filter (!ignores ·)
  if b.count a "希" > 0 then flags := flags.filter (!ignores ·)
  return flags.eraseDups

def direction (z : String) (axes : List String) : String :=
  let bits := [("横向移动",1),("竖向移动",2),("斜向移动",3)]
  let mask := bits.foldl (fun m (k,d) => if axes.contains k then m ^^^ d else m) (0 : Nat)
  (boards[boards.idxOf z ^^^ mask]?).getD z

structure Limits where
  blocked : List String := []
  locked : List String := []
  free : List String := []
  protection : List String := []
  origins : List Key := []
  hermit : Bool := false
  soldier : Bool := false
  deriving Inhabited, Repr, DecidableEq

def Board.protectedCards (b : Board) (lim : Limits) :=
  if b.living "从者" then b.live.filter fun a =>
    a != "从者" && ("大人物" :: "大小姐" :: lim.protection).contains a
  else []

def permitted (c : Config) (b : Board) (lim : Limits) (a z : String) : String :=
  let start := b.position a
  let free := lim.free.contains a || (b.dead.contains a && currentRole c b a == some "丧尸")
  let allowed := boards.contains z || (a == "仙人" && lim.hermit && z == "远方")
  if !allowed || lim.locked.contains a || lim.blocked.contains start || lim.blocked.contains z ||
      (!free && Tables.characters.any (fun k => k.name == a && k.forbidden.contains z))
  then start else z

structure Movement where
  follow : Option String
  locations : List Key
  deriving Repr, DecidableEq

def movementOptions (c : Config) (b : Board) (lim : Limits) (ms : List Move) : List Movement :=
  if !compatible ms then [] else
  let direct := fun a =>
    let target := ("远方" :: boards).find? fun z => ms.any (fun m => m.card == a && m.dest == z)
    (target.map (permitted c b lim a)).getD (b.position a)
  let follow := (b.protectedCards lim).filter fun a =>
    (lim.origins.lookup a).getD (b.position a) == b.position "从者" && direct a != b.position a
  let choices := if follow.isEmpty then [none] else follow.map some
  choices.map fun f =>
    let dest := (f.map fun a => permitted c b lim "从者" (direct a)).getD (direct "从者")
    ⟨f,b.loc.map fun (a,_) => (a, if a == "从者" then dest else direct a)⟩

def Move.key (m : Move) := [m.source,m.card,m.dest]

def Movement.actual (m : Movement) (b : Board) (ms : List Move) :=
  (ms.mergeSort (fun a b => a.key ≤ b.key)).map fun r => (r.source,r.card,r.dest,m.locations.lookup r.card != b.loc.lookup r.card)
end Forward
