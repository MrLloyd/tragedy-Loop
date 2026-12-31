import Protagonist.ModuleLetterFriendly

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a : String}
    {q : Query} {root t : State} {snap : Snapshot} {env : Row} {lib : Library}
    {p : Panel} {w : Row} {r : Read}

open Rule.Friendly.Evidence Rule.Agree
variable {j : Lean.Json} {u : State} {n : Normal} {l : Label} {guard : E}
    {out : Machine.Exit} {k : String} {xs : List String} {wins : V}

def pending := ["六步尾","九步尾","任意步尾"]
def midLock (k : String) := E.call "LL.验锁" (txt k)
def optionalWin := E.cond Round.isEnd (midLock "6") (Casting.f "winners")
def responseWin (deny : E) := E.cond deny (Casting.f "winners") Friendly.lockedB
def writesWin (n : Node) (val : E) := Phase.ready n && containsWrite n.effect.patch "winners" val
def continueAt (n : Node) (guard : E) (k : String) :=
  Rule.Event.Evidence.preReset n "winners" (seatsOf []) ||
  (stableField n "winners" && !pending.contains n.key) ||
  (writesWin n Phase.win && condition (Casting.empty Phase.win) guard) ||
  (n.key == "交替" && (k == "九步尾" || sameE guard (Casting.empty (midLock "9")))) ||
  (n.key == "五任意" && (k == "六步尾" || sameE guard Round.isAct || sameE guard Round.isFriend ||
    sameE guard (both Round.isEnd (Casting.empty (midLock "6"))))) ||
  (n.key == "拒绝判定" && (k == "任意步尾" || k == "友好发动"))

def progressWin (n : Node) (guard : E) : Rule.Space.Cost.Target → Bool
  | .jump k => continueAt n guard k
  | _ => true

theorem lock_graph : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun e => progressWin n e.1 (target e.2))) = true := by decide +kernel

theorem writesGraph : Round.program.nodes.all (fun n =>
    (n.key != "交替" || writesWin n (midLock "9")) &&
    (n.key != "五任意" || writesWin n optionalWin)) = true := by decide +kernel

def Holds (a b : Snapshot) := ∀ k, k ≠ "finaleRecords" → a.now.lookup k = b.now.lookup k

theorem locked_write (e : Transit t u l n env guard out)
    {x} (check : writesWin n.node x) :
    ∃ mid v, Holds mid (Rule.Progress.view n.node.point t) ∧
      eval Round.program.library mid (env ++ n.env) x = .ok v ∧ u.now.lookup "winners" = some v := by
  obtain ⟨ready,place⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨before,mid,v,rows,inst,run,look⟩ := commit_lookup e.run e.bound (containsWrite_mem place)
  refine ⟨_,_,?_,run,look⟩
  intro a diff
  apply Phase.lifted
  apply (install_frame inst).2.2 a
  left
  rw [writes_names rows]
  intro h
  obtain ⟨b,here,rfl⟩ := List.mem_map.mp h
  exact diff (eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).1 b here))

def vacant (s : State) := Invariant.items s.now "winners" = []

theorem clear {x} {snap' : Snapshot}
    (same : eval Round.program.library snap env x = eval Round.program.library snap' env x)
    (read : eval Round.program.library snap env x = .ok wins)
    (look : u.now.lookup "winners" = some wins)
    (test : eval Round.program.library snap' env (Casting.empty x) = .ok (.b true)) :
    vacant u := by
  obtain ⟨_,_,nil⟩ := Finale.Answers.empty_run test
  rw [same,nil] at read
  cases read
  simp [vacant,Invariant.items,look]

end Joint.ModuleSupport.Letters
