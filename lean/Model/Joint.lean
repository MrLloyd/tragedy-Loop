import Model.Opening
namespace Forward

def add (src a k : String) (n := 1) : Request := ⟨src,.add (a,k),n⟩
def sub (src a k : String) (n := 1) : Request := ⟨src,.remove (a,k),n⟩
def kill (src a : String) : Request := ⟨src,.kill a,1⟩
def loss (src : String) : Request := ⟨src,.protagonist,1⟩
def gain (src : String) : Request := ⟨src,.meterUp,1⟩

structure Part where
  who : Seats := []
  args : List String := []
  rs : List Request := []
  moves : List Move := []
  writes : List Job := []
  messages : List Message := []
  todo : List Segment := []
  follow : Option FollowOp := none
  deriving Repr, Inhabited

def options (who : String) (xs : List String) (f : String → Part) :=
  xs.map fun a => {f a with who := [who],args := [a]}

def products {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs::xss =>
    let rest := products xss
    xs.flatMap fun a => rest.map (a::·)

def joint (name : String) (parts : List (List Part)) (run : List Part → Change) :
    Except String Live := do
  let combos := (products (parts.map fun xs => if xs.isEmpty then [default] else xs)).filter
    fun xs => compatible (xs.flatMap Part.moves)
  let first::_ := combos | throw "同批参数冲突"
  let group := allSeats.filter fun i => first.any (·.who.contains i)
  if group.isEmpty then return .auto fun _ => run first
  let tag := fun (xs : List Part) => Value.choice name (xs.flatMap fun a =>
    if a.who.isEmpty then [] else a.who ++ a.args ++ [";"])
  choose group (combos.map tag) fun v =>
    let xs := (combos.find? (fun ys => tag ys == v)).getD first
    let (q,msgs) := run xs
    let priv := xs.filterMap fun a =>
      if a.who.isEmpty then none else some (Message.mk a.who "选择" a.args)
    (q,priv ++ msgs)

def Core.submitParts (p : Core) (c : Config) (n : Nat) (src : String) (xs : List Part)
    (tail : List Program := []) (done : List Completion := []) : Change :=
  let (origins,writes) := (xs.flatMap Part.writes).partition (·.name == "移动原点")
  let q := origins.foldl (fun a j => a.write c n j) p
  let ms := xs.flatMap Part.messages
  (q.batch n src (xs.flatMap Part.rs) (xs.flatMap Part.moves) tail done ms writes,[])

def reveal (a r : String) : Part :=
  {messages := [announce "揭示" [a,r]],writes := [⟨"揭示",[a,r]⟩]}

def abilityOrigins (b : Board) (a : String) :=
  (b.position a :: (if a == "大人物" then b.territory.toList else
    if a == "UP主" then b.ex.filterMap fun (_,t) => if b.living t then some (b.position t) else none
    else [])).eraseDups

def nearAt (b : Board) (a z : String) :=
  if b.living a then a :: (b.atArea z).erase a else []

def limitOf (a : String) :=
  ((Tables.characters.find? (·.name == a)).bind Character.limit).getD 0

def hasAttribute (a tag : String) :=
  Tables.characters.any fun k => k.name == a && k.attrs.contains tag

def corpses (c : Config) (b : Board) (z : String) :=
  let actual := b.dead.filter (b.position · == z)
  if c.m == "HSA" && boards.contains z then
    actual ++ (List.range (b.count z "密")).map fun i => z ++ "#" ++ toString (i+1)
  else actual
end Forward
