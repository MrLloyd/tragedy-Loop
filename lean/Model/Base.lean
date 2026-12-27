import Model.Config
import Model.Recovery
namespace Forward

abbrev Hero := Fin 3
abbrev Seats := List String
def heroes : Seats := ["0","1","2"]
def allSeats := "J" :: heroes
abbrev Key := String × String

inductive Value where
  | leader (i : Hero)
  | area (z : String)
  | vote (giveUp : Bool)
  | answer (key : Key) (role : String)
  | play (cards : List (String × Nat)) (targets : List String)
  | choice (name : String) (args : List String)
  deriving DecidableEq, Repr, Inhabited

inductive LetterOrder where
  | ABC | ACB | BAC | BCA | CAB | CBA
  deriving DecidableEq, Repr, Inhabited

def LetterOrder.letters : LetterOrder → List String
  | .ABC => ["A","B","C"]
  | .ACB => ["A","C","B"]
  | .BAC => ["B","A","C"]
  | .BCA => ["B","C","A"]
  | .CAB => ["C","A","B"]
  | .CBA => ["C","B","A"]

inductive Label where
  | auto
  | pick (group : Seats) (arg : Value)
  | draw (order : LetterOrder)
  deriving DecidableEq, Repr, Inhabited

structure Message where
  audience : Seats
  kind : String
  args : List String
  deriving Repr, DecidableEq

def announce (kind : String) (args : List String) : Message := ⟨allSeats,kind,args⟩

structure InitialView where
  m : String
  loops : Nat
  days : Nat
  talk : Nat
  d : Option Nat
  calendar : List (Nat × String × String)
  rules : List String
  roles : List String
  incidents : List String
  secret : Option Config
  deriving Repr, DecidableEq

def firstView (c : Config) (seat : String) : InitialView :=
  ⟨c.m,c.loops,c.days,c.talk,c.d,c.calendar.map (fun e => (e.day,e.title,e.note)),
   c.rules.map Rule.name,c.roles.map Identity.name,c.events.map Incident.name,
   if seat == "J" then some c else none⟩

inductive Cursor where
  | leader | before | henchman | letters | discuss | reset | prepare | answer
  | judge (key : Key) (role : String)
  | active
  | finish (who : Seats)
  deriving Repr, DecidableEq, Inhabited

structure Board where
  /- 稀疏表。位置缺项是候场，身份缺项沿用制作值，牌区缺项是库存。 -/
  loc : List (String × String) := []
  dead : List String := []
  roles : List (String × Role) := []
  tokens : List (Key × Nat) := []
  zones : List (Card × Zone) := []
  placedAt : List (Card × List String) := []
  ex : List (Nat × String) := []
  meter : Option Nat := none
  territory : Option String := none
  deriving Repr, DecidableEq, Inhabited

def Config.entities (c : Config) : List String :=
  if c.names.contains "临时工" then "临时工？" :: c.names else c.names

def Board.position (b : Board) (a : String) := (b.loc.lookup a).getD "候场"

def roleAt (c : Config) (b : Board) (a : String) : Option Role :=
  (b.roles.lookup a).orElse fun _ =>
    (c.find (if a == "临时工？" then "临时工" else a)).bind c.originalRole

def Board.safe (c : Config) (b : Board) : Prop :=
  (b.loc.map Prod.fst).Nodup ∧
  (∀ p ∈ b.loc, p.1 ∈ c.entities ∧ p.2 ∈ "移除" :: "远方" :: boards) ∧
  (∀ a ∈ b.dead, a ∈ c.entities ∧ b.position a ≠ "候场") ∧
  (∀ p ∈ b.tokens, p.1.1 ∈ c.entities ∨ (p.1.1 ∈ boards ∧ p.1.2 = "密" ∧ p.2 ≤ 3)) ∧
  ((b.tokens.filter (·.1.2 == "护")).map Prod.snd).sum ≤ 1 ∧
  (b.zones.map Prod.fst).Nodup ∧ (b.placedAt.map Prod.fst).Nodup ∧
  (∀ pair ∈ b.zones, match pair.2 with
    | .hidden t | .revealed t => t ∈ (b.placedAt.lookup pair.1).getD []
    | _ => b.placedAt.lookup pair.1 = none) ∧
  ((b.zones.filterMap fun (card,z) =>
     match z with
     | .hidden t | .revealed t => some (card.owner == .author,t)
     | _ => none)).Nodup ∧
  (b.meter.isSome = ["WM","AHR","MC"].contains c.m)

end Forward
