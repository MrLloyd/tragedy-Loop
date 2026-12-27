import Model.State
namespace Forward

abbrev Change := Core × List Message

def guesses (names : List String) : Nat → List (List String)
  | 0 => [[]]
  | n+1 => let rest := guesses names n; names.flatMap fun a => rest.map (a::·)

def digitWord (alphabet : List String) : Nat → Nat → List String
  | 0,_ => []
  | k+1,i =>
    let base := alphabet.length ^ k
    alphabet[i / base]?.getD "" :: digitWord alphabet k (i % base)

inductive Instruction where
  | terminal
  | auto (run : Unit → Change)
  | pick (who : Seats) (first : Value) (rest : List Value) (run : Value → Change)
  | grid (who : Seats) (hands : List (List (String × Nat))) (positions : List (List String)) (valid : hands ≠ [] ∧ positions ≠ []) (run : Value → Change)
  | power (who : Seats) (name : String) (alphabet : List String) (length : Nat) (valid : length = 0 ∨ alphabet ≠ []) (run : List String → Change)
  | draw (run : LetterOrder → Change)

/-- 只有根游标 finish 可产生 terminal。证明字段在编译时擦除。 -/
structure Live where
  instruction : Instruction
  openDomain : instruction ≠ .terminal

def Live.auto (f : Unit → Change) : Live := ⟨.auto f,by simp⟩
def Live.pick (g : Seats) (first : Value) (rest : List Value) (f : Value → Change) : Live :=
  ⟨.pick g first rest f,by simp⟩
def Live.grid (g : Seats) (hs : List (List (String × Nat))) (ps : List (List String))
    (h : hs ≠ [] ∧ ps ≠ []) (f : Value → Change) : Live := ⟨.grid g hs ps h f,by simp⟩
def Live.power (g : Seats) (k : String) (xs : List String) (n : Nat)
    (h : n = 0 ∨ xs ≠ []) (f : List String → Change) : Live := ⟨.power g k xs n h f,by simp⟩

def orders := [LetterOrder.ABC,.ACB,.BAC,.BCA,.CAB,.CBA]

def Instruction.labels : Instruction → List Label
  | .terminal => []
  | .auto _ => [.auto]
  | .pick g a xs _ => (a::xs).map (.pick g)
  | .grid g xs ys _ _ => xs.flatMap fun x => ys.map fun y => Label.pick g (.play x y)
  | .power g name xs n _ _ => (guesses xs n).map fun ys => .pick g (.choice name ys)
  | .draw _ => orders.map .draw

def Instruction.apply? (i : Instruction) (l : Label) : Option Change :=
  match i,l with
  | .auto f,.auto => some (f ())
  | .pick g a xs f,.pick h x =>
    if g == h && (a::xs).contains x then some (f x) else none
  | .grid g xs ys _ f,.pick h (.play x y) =>
    if g == h && xs.contains x && ys.contains y then some (f (.play x y)) else none
  | .power g name xs n _ f,.pick h (.choice k ys) =>
    if g == h && name == k && ys.length == n && ys.all xs.contains then some (f ys) else none
  | .draw f,.draw o => some (f o)
  | _,_ => none

def sliceBy {α : Type} (total offset size : Nat) (atIndex : Nat → α) :=
  (List.range (min size (total - offset))).map fun k => atIndex (offset+k)

def Instruction.page (i : Instruction) (offset size : Nat) : List Label :=
  match i with
  | .power g name xs n _ _ =>
    sliceBy (xs.length ^ n) offset size fun k =>
      .pick g (.choice name (digitWord xs n k))
  | .grid g xs ys _ _ =>
    sliceBy (xs.length * ys.length) offset size fun k =>
      .pick g (.play (xs[k / ys.length]?.getD []) (ys[k % ys.length]?.getD []))
  | _ => (i.labels.drop offset).take size

def discussion (s : State) : Seats :=
  match s.now.pc with
  | .leader | .before | .discuss | .letters => heroes
  | .answer | .judge .. => s.now.eligible
  | .finish _ => []
  | _ => if s.config.talk == 1 then heroes else []

def questionKeys (c : Config) : List Key :=
  c.roster.flatMap fun a =>
    if (c.originalRole a).any (·.back.isSome) then [(a.name,"表"),(a.name,"里")] else [(a.name,"单")]

def correct (c : Config) (key : Key) (answer : String) :=
  let r := (c.find key.1).bind c.originalRole
  (r.any fun role => (if key.2 == "里" then role.back else some role.front) == some answer) ||
  (c.m == "BTX+" && c.extra.t == some key.1 && answer == "平民")

def unresolvedKeys (c : Config) (p : Core) := (questionKeys c).filter (!p.answered.contains ·)

def finish (p : Core) (w : Seats) : Change :=
  ({p with pc := .finish w, stack := [],phase := "终局"},[announce "终局" w])

def prepare (c : Config) (p : Core) : Change :=
  let loc := c.roster.filterMap fun a =>
    (if a.name == "手下" then p.henchman else a.origin).map fun z => (a.name,z)
  let b := {clearBoard c with loc,zones := p.board.zones,ex := p.board.ex.map (fun (i,_) => (i,"库存"))}
  let next := {p with board := b, pc := .answer, phase := "答题", answered := [],limits := {}, tasks := [],stack := []}
  let msgs := [announce "资格" p.eligible, announce "复原" (loc.flatMap fun (a,z) => [a,z])]
  if (questionKeys c).isEmpty then
    let (last,more) := finish next p.eligible
    (last,msgs ++ more)
  else (next,msgs)

def judgment (c : Config) (p : Core) (key : Key) (answer : String) : Change :=
  let ok := correct c key answer
  let marked := {p with pc := .answer, answered := key :: p.answered}
  let (next,msgs) := if !ok then finish p ["J"] else
    if (unresolvedKeys c marked).isEmpty then finish marked p.eligible else (marked,[])
  (next, announce "判定" [if ok then "正确" else "错误"] :: msgs)

def discussionStart (c : Config) (p : Core) : Core :=
  {p with phase := "商议",pc := if c.m == "LL" && p.loop == 1 then .letters else .discuss}

def distribute (p : Core) (o : LetterOrder) : Change :=
  ({p with letters := some o,pc := .discuss},
   (heroes.zip o.letters).map fun (i,u) => ⟨[i],"字母",[u]⟩)

def discuss (p : Core) (choice : Option Bool) : Change :=
  let msgs := choice.toList.map fun b =>
    Message.mk heroes "商议" [if b then "一致放弃" else "未一致"]
  if choice == some true then
    ({p with pc := .prepare,phase := "决战准备",eligible := heroes},msgs)
  else ({p with pc := .reset,phase := "复原",day := 1},msgs)

end Forward
