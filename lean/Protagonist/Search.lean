import Protagonist.Input
import Protagonist.Stages

/-! 以一个具体制作和一条同根前缀作存在性查询。计数不参与接受判定。
    开关仅供内部原始边对照，协议不接收开关或搜索种子。 -/
namespace Joint
open Lean Rule Machine

structure Switches where
  sources : Bool := true
  events : Bool := true
  deriving Repr

structure Counts where
  steps : Nat := 0
  sequences : Nat := 0
  effects : Nat := 0
  pairs : Nat := 0
  deriving ToJson, Repr, Inhabited

def Counts.plus (a b : Counts) : Counts :=
  ⟨a.steps+b.steps, a.sequences+b.sequences, a.effects+b.effects, a.pairs+b.pairs⟩

structure Report where
  hit : Option State := none
  counts : Counts := {}
  failed : Bool := false
  deriving Inhabited

def firstHit (visit : α → Report) : List α → Report
  | [] => {}
  | x::xs =>
    let r := visit x
    if r.hit.isSome then r
    else
      let t := firstHit visit xs
      {t with counts := r.counts.plus t.counts, failed := r.failed || t.failed}

def phaseOf (s : State) : String :=
  match s.now.lookup "phase" with
  | some (.key _ p) => p
  | _ => ""

/-- 审计对照可推迟某一段的前缀检查。停止时仍须核对全列。 -/
def checkNow (opts : Switches) (s : State) : Bool :=
  if opts.sources && opts.events then true else
  match phaseOf s with
  | "5" | "9" => opts.sources
  | "7" => opts.events
  | _ => true

def explored (pt : Nat) (r : Report) : Report :=
  let c : Counts := ⟨1, if pt == 53 || pt == 54 then 1 else 0,
    if pt == 310 then 1 else 0, if pt == 20 then 1 else 0⟩
  {r with counts := c.plus r.counts}

def edge (s : State) (n : Normal) (visit : State → Report) (l : Label) : Report :=
  match execute Round.program s n l with
  | .error _ => {failed := true}
  | .ok t => explored n.node.point (visit t)

/-- 同一完整父状态、目标、深度下重复的相同标签只算一次。 -/
def nextRows (opts : Switches) (h : Target) (s : State) (n : Normal) :=
  Space.uniq (choicesWith opts.sources h s n)

def search (opts : Switches) (h : Target) (s : State) (depth : Nat) : Report :=
  if exactView h s then {hit := some s}
  else if checkNow opts s && !fits h s then {}
  else match depth with
    | 0 => {}
    | d+1 =>
      match normalize Round.program s with
      | .error _ => {failed := true}
      | .ok none => {}
      | .ok (some n) =>
        firstHit (edge s n (fun t => search opts h t d)) (nextRows opts h s n)

def begin? (q : Query) (j : Json) : Except String (Option State) := do
  if (Casting.parse j).isOk then
    let s ← Flow.beginGame Round.program Round.extra j
    if q.agrees j s then return some s
  return none

def inspectCandidate (opts : Switches) (q : Query) (j : Json) (depth : Nat) : Report :=
  match begin? q j with
  | .error _ => {failed := true}
  | .ok none => {}
  | .ok (some s) => search opts q.target s depth

end Joint
