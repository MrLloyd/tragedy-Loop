namespace Forward

/-- G2 的在场存活卡，位置包含远方。 -/
structure Living where
  card : String
  area : String
  deriving Repr, DecidableEq

structure DeathRequest where
  scope : String
  source : String
  holder : String
  victim : String
  deriving Repr, DecidableEq

def neighbors (board : List Living) (a : Living) : List String :=
  (board.filter fun b => b.area == a.area && b.card != a.card).map Living.card

/-- FS.I6 在阶段九冻结盘上求值，来源留在请求中。 -/
def solitary (scope src : String) (board : List Living) (a : Living) : Option DeathRequest :=
  match neighbors board a with
  | [b] => some ⟨scope, src, a.card, b⟩
  | _ => none

def fsI6 := solitary "FS" "FS.I6"
def btxI8 := solitary "BTX" "BTX.I8"
def plusI9 := solitary "BTX+" "BTX+.I9"

def forcedKiller (m : String) (board : List Living) (holder : String) :
    Except String (Option DeathRequest) := do
  let some a := board.find? (·.card == holder) | return none
  match m with
  | "FS" => return fsI6 board a
  | "BTX" => return btxI8 board a
  | "BTX+" => return plusI9 board a
  | _ => throw "未迁移的配置"

end Forward
