import Protagonist.Frontier

/-! 每次前沿推进同时产生纯定义的等式和真实单步调用链。 -/
namespace Joint.Frontier
open Rule Machine StepReuse StepReuse.Traversal

variable {o : Owner} {b : Bool} {p : Scope o b}
variable (w : String) (a : StepReuse.Address)

def runEdges (s : State) (n : Normal) (t : Trial p) (ls : List Label) :
    Run t (edges s n ls) :=
  match ls with
  | [] => done t ({} : Deck)
  | l :: tail =>
    bind (fun _ => original (.exec w s n l))
      (ask t a (.exec w s n l))
      (fun v => (child v).join (edges s n tail)) fun v u =>
        Traversal.map (fun _ => edges s n tail) (runEdges s n u tail) (child v).join

def runBatch (fast : Bool) (h : Target) (s : State) (t : Trial p)
    (n : Normal) (visited : List Label) (before : Bool) :
    Run t (batch fast h s n visited before) :=
  let chosen := remaining fast h s n visited
  Traversal.map (fun _ => edges s n chosen) (runEdges w a s n t chosen)
    (holding fast h s n before visited chosen (hasGap fast before n (visited ++ chosen))).join

def runFresh (fast : Bool) (h : Target) (s : State) (t : Trial p)
    (z : Result (Option Normal)) : Run t (fresh fast h s z) := by
  cases z with
  | error _ => exact done t ({failed := true} : Deck)
  | ok m =>
    cases m with
    | none => exact done t (close s none)
    | some n => exact runBatch w a fast h s t n [] false

def runLeaf (fast : Bool) (h : Target) (x : Leaf) (t : Trial p) :
    Run t (advance fast h x) := by
  unfold advance
  split
  · exact done t (keep x)
  · split
    · exact bind (fun _ => original (.norm w x.state)) (ask t a (.norm w x.state))
        (fresh fast h x.state) (fun z u => runFresh w a fast h x.state u z)
    · rename_i n ls _
      exact runBatch w a fast h x.state t n ls x.parked

def runSweep (fast : Bool) (h : Target) (t : Trial p) (xs : List Leaf) :
    Run t (sweep fast h xs) :=
  match xs with
  | [] => done t ({} : Deck)
  | x :: tail =>
    bind (fun _ => advance fast h x) (runLeaf w a fast h x t)
      (fun y => y.join (sweep fast h tail)) fun y u =>
        Traversal.map (fun _ => sweep fast h tail) (runSweep fast h u tail) y.join

theorem idle_leaf {fast h x} (ok : idle fast h x = true) :
    advance fast h x = keep x := by simp [advance,ok]

theorem idle_sweep {fast h xs} (ok : List.all xs (idle fast h) = true) :
    sweep fast h xs = {todo := xs} := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨head,tail⟩ := ok
    rw [sweep,idle_leaf head,ih tail]
    rfl

theorem stopped (fast h d) (deck : Deck) (ok : deck.todo.all (idle fast h) = true) :
    pump fast h d deck = deck := by
  have frozen : wave fast h deck = deck := by
    rw [wave,idle_sweep ok]
    simp [Deck.join]
  induction d with
  | zero => rfl
  | succ d ih => rw [pump,frozen,ih]

def runPump (fast : Bool) (h : Target) (t : Trial p) (deck : Deck) (d : Nat) :
    Run t (pump fast h d deck) :=
  match d with
  | 0 => done t deck
  | d+1 =>
    if eq : deck.todo.all (idle fast h) then by
      rw [stopped _ _ _ _ eq]
      exact done t deck
    else
      bind (fun _ => sweep fast h deck.todo) (runSweep w a fast h t deck.todo)
        (fun y => pump fast h d (y.join {settled := deck.settled, failed := deck.failed}))
        fun y u => runPump fast h u
          (y.join {settled := deck.settled, failed := deck.failed}) d

end Joint.Frontier
