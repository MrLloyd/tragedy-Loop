import Protagonist.StepTraversal

/-! 一份原写法的一棵持久前缀树。done 保存已结清节点，todo 保存尚可续算的节点。
    快速域以外的行只在完整轮补算。 -/
namespace Joint.Frontier
open Rule Machine

structure Leaf where
  state : State
  rest : Option (Normal × List Label) := none

structure Deck where
  todo : List Leaf := []
  settled : List (State × Option Normal) := []
  failed : Bool := false

def Deck.seed (s : State) : Deck := {todo := [⟨s,none⟩]}
def Deck.states (a : Deck) := a.todo.map Leaf.state ++ a.settled.map Prod.fst
def Deck.join (a b : Deck) : Deck :=
  ⟨a.todo ++ b.todo, a.settled ++ b.settled, a.failed || b.failed⟩

def child : Result State → Deck
  | .ok t => .seed t
  | .error _ => {failed := true}

def edges (s : State) (n : Normal) : List Label → Deck
  | [] => {}
  | l :: ls => (child (execute Round.program s n l)).join (edges s n ls)

def close (s : State) (n : Option Normal) : Deck := {settled := [(s,n)]}
def keep (x : Leaf) : Deck := {todo := [x]}

def fresh (fast : Bool) (h : Target) (s : State) : Result (Option Normal) → Deck
  | .error _ => {failed := true}
  | .ok none => close s none
  | .ok (some n) =>
    if fast then
      let ls := nextRows {} h s n
      (keep ⟨s,some (n,ls)⟩).join (edges s n ls)
    else (close s (some n)).join (edges s n (Space.uniq n.labels))

def restRows (n : Normal) (ls : List Label) :=
  Space.uniq (n.labels.filter fun l => !ls.contains l)

def advance (fast : Bool) (h : Target) (x : Leaf) : Deck :=
  if !fits h x.state || (fast && exactView h x.state) then keep x
  else match x.rest with
    | none => fresh fast h x.state (normalize Round.program x.state)
    | some (n,ls) =>
      if fast then keep x
      else (close x.state (some n)).join (edges x.state n (restRows n ls))

def sweep (fast : Bool) (h : Target) : List Leaf → Deck
  | [] => {}
  | x :: xs => (advance fast h x).join (sweep fast h xs)

def wave (fast : Bool) (h : Target) (a : Deck) :=
  (sweep fast h a.todo).join {settled := a.settled, failed := a.failed}

def pump (fast : Bool) (h : Target) : Nat → Deck → Deck
  | 0, a => a
  | d+1, a => pump fast h d (wave fast h a)

end Joint.Frontier
