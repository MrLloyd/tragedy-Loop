import Model.Round
import Model.Panel
namespace Forward
def instruction (s : State) : Except String Instruction := do
  let c := s.config
  let p := s.now
  match p.pc with
  | .leader =>
    return .pick heroes (.leader 0) [.leader 1,.leader 2] fun v =>
      let i := match v with | .leader n => n | _ => 0
      ({p with leader := some i,pc := .before},[])
  | .before =>
    return .auto fun _ =>
      if c.names.contains "手下" then ({p with pc := .henchman},[])
      else (discussionStart c p,[])
  | .henchman =>
    return .pick ["J"] (.area "医院") (boards.tail.map Value.area) fun v =>
      let z := match v with | .area a => a | _ => ""
      (discussionStart c {p with henchman := some z},[⟨["J"],"初区",[z]⟩])
  | .letters => return .draw (distribute p)
  | .discuss =>
    if c.d == some 1 then
      return .pick heroes (.vote false) [.vote true] fun v => discuss p (some (v == .vote true))
    return .auto fun _ => discuss p none
  | .prepare => return .auto fun _ => prepare c p
  | .answer =>
    let roles := ("平民" :: c.roles.map Identity.name).eraseDups
    let domain := (unresolvedKeys c p).flatMap fun k => roles.map (Value.answer k)
    let first::rest := domain | throw "答题域为空"
    return .pick p.eligible first rest fun v =>
      let (key,r) := match v with | .answer k x => (k,x) | _ => (("",""),"")
      ({p with pc := .judge key r}, [announce "作答" [key.1,key.2,r]])
  | .judge k r => return .auto fun _ => judgment c p k r
  | .finish _ => return .terminal
  | .reset => return .auto fun _ => restore c p
  | .active => (roundInstruction s).map Live.instruction

def appendEdge (s : State) (l : Label) (delta : Change) : State :=
  {s with now := delta.1, log := s.log ++ [⟨l,delta.2,delta.1⟩]}

def enabled (s : State) := (instruction s).map Instruction.labels

def step (s : State) (l : Label) : Except String State := do
  let i ← instruction s
  let some d := i.apply? l | throw "非法标签"
  let extra := differences s.config s.now d.1
  let (visible,privateChanges) := extra.partition (·.kind == "盘面")
  let ordered := if d.2.any (fun m => ["C推理","事件","终局"].contains m.kind)
    then d.2 ++ extra else visible ++ d.2 ++ privateChanges
  return appendEdge s l (d.1,ordered)

def successors (s : State) (offset size : Nat) : Except String (List State) := do
  let i ← instruction s
  (i.page offset size).mapM (step s)

abbrev Visible := String × List String

def project (i : String) (msgs : List Message) : List Visible :=
  msgs.filterMap fun m => if m.audience.contains i then some (m.kind,m.args) else none

def observe (s : State) (seat : String) (n : Nat) : Option (InitialView × List Visible) :=
  if allSeats.contains seat && n <= s.log.length then
    some (firstView s.config seat,(s.log.take n).flatMap fun e => project seat e.messages)
  else none

def replay (s : State) : List Label → Except (Nat × String) State
  | [] => .ok s
  | l::ls =>
    match step s l with
    | .error e => .error (s.log.length,e)
    | .ok t => replay t ls
end Forward
