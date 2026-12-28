import Protagonist.Observation
import Protagonist.Cards
import Protagonist.Occurrence
import Protagonist.Sources

/-! G6 放置的必要观察关系与 G7/G9 来源反查。按席切序列，不要求给出内部步号。 -/
namespace Joint
open Rule Rule.Machine Rule.Space

namespace Cards

def remaining : String → Option Nat
  | "后手放置" => some 4
  | "放置0" => some 3
  | "放置1" => some 2
  | "放置2" => some 1
  | _ => none

structure Table where
  seat : String
  backs : List (List String)
  faces : Option (List (List String))
  own : Option (List String)

def table (s : State) (k : Nat) (v : Joint.View) : Table :=
  let rest := v.msgs.drop (visible s v.seat).length
  let panels := rest.filter (·.1 == "盘面")
  let own := match rest[1]? with
    | some ("暗置",args) => some args
    | _ => none
  ⟨v.seat, panelRows (panels.headD ("",[])).2, panels[k]?.map (panelRows ·.2), own⟩

def supports (rows : List Table) : Support
  | .pair (.key "席" p) (.pair (.key "牌" face) (.n i)), .key "位置" y =>
    let row := fun f => ["放置",p,y,"=",f]
    rows.all fun t =>
      t.backs.contains (row "背") &&
      t.faces.all (·.contains (row face)) &&
      (p != t.seat || t.own.all (· == [face, toString i, y]))
  | _, _ => true

def relation (h : Target) (s : State) (n : Normal) : Support :=
  match remaining n.node.key with
  | none => fun _ _ => true
  | some k => supports (h.map (table s k))

def reduce (e : Support) : Domain V → List (List V)
  | .cross (.choose k hand) (.inject j places) =>
    if k = j then rows e k hand places
    else (Domain.cross (.choose k hand) (.inject j places)).enumerate
  | d => d.enumerate

def evidence (e : Support) (row : List V) : Domain V → Prop
  | .cross (.choose k _) (.inject j _) =>
    if k = j then paired e (row.take k) (row.drop k) else True
  | _ => True

theorem reduce_iff (e : Support) (d : Domain V) (row : List V) :
    row ∈ reduce e d ↔ row ∈ d.enumerate ∧ evidence e row d := by
  cases d <;> try simp only [reduce, evidence, and_true]
  case cross a b =>
    cases a <;> try simp only [reduce, evidence, and_true]
    case choose k hand =>
      cases b <;> try simp only [reduce, evidence, and_true]
      case inject j places =>
        by_cases same : k = j
        · subst j
          simpa only [reduce,evidence,if_pos rfl] using rows_exact e k hand places row
        · simp only [reduce,evidence,if_neg same,and_true]
end Cards

/-- 针对目标变化，将匹配标签调至前方。其余分支含静默、间接和零次来源。 -/
def ranked (hit : Label → Bool) (xs : List Label) :=
  xs.filter hit ++ xs.filter (fun x => !hit x)

theorem ranked_mem (hit : Label → Bool) (xs : List Label) (x : Label) :
    x ∈ ranked hit xs ↔ x ∈ xs := by
  cases h : hit x <;> simp [ranked,h]

def nextTokens (h : Target) (s : State) : List String :=
  h.flatMap fun v =>
    match v.msgs[(visible s v.seat).length]? with
    | some (kind,args) => kind::args
    | none => []

def choicesWith (enabled : Bool) (h : Target) (s : State) (n : Normal) : List Label :=
  let xs := (Cards.reduce (Cards.relation h s n) n.dom).map (Label.mk n.mode)
  if n.node.point == 301 && (Occurrence.limitOf s).isSome then
    ranked (Occurrence.priority s h) xs
  else if enabled && [33,53,54,501,508].contains n.node.point then
    ranked (Sources.targetSources n.node (nextTokens h s)) xs
  else xs

def choices (h : Target) (s : State) (n : Normal) := choicesWith true h s n

/-- 仅放置域要求每对实例与位置在本席已知行有支持。 -/
def PlacementEvidence (h : Target) (s : State) (n : Normal) (l : Label) : Prop :=
  Cards.evidence (Cards.relation h s n) l.values n.dom

theorem choicesWith_exact {enabled : Bool} {h : Target} {s : State} {n : Normal} {l : Label} :
    l ∈ choicesWith enabled h s n ↔ l ∈ n.labels ∧ PlacementEvidence h s n l := by
  rcases l with ⟨m,row⟩
  unfold choicesWith
  split <;> (try split) <;> simp [ranked_mem, Normal.labels, Cards.reduce_iff, PlacementEvidence,
    and_assoc, and_left_comm, and_comm]

theorem choicesWith_subset {enabled : Bool} {h : Target} {s : State} {n : Normal} {l : Label}
    (mem : l ∈ choicesWith enabled h s n) : l ∈ n.labels :=
  (choicesWith_exact.mp mem).1

theorem choicesWith_complete {enabled : Bool} {h : Target} {s : State} {n : Normal} {l : Label}
    (legal : l ∈ n.labels) (seen : PlacementEvidence h s n l) :
    l ∈ choicesWith enabled h s n :=
  choicesWith_exact.mpr ⟨legal,seen⟩

theorem choices_subset {h : Target} {s : State} {n : Normal} {l : Label}
    (mem : l ∈ choices h s n) : l ∈ n.labels :=
  choicesWith_subset mem

theorem choices_complete {h : Target} {s : State} {n : Normal} {l : Label}
    (legal : l ∈ n.labels) (seen : PlacementEvidence h s n l) : l ∈ choices h s n :=
  choicesWith_complete legal seen

end Joint
