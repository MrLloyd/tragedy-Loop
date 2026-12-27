import Rules.AnswerMark
namespace Rule.Finale.Answers
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting Round Rule.Progress Agree

def clear := E.empty .seq questionT
def insertKey := E.call "G9.已答" Flow.answer
def route (n : Node) (g : E) : Target → Bool
  | .nested => false
  | .jump "答题" =>
    n.effect.pre.isEmpty &&
    ("eligible"::fixed).all (fun k => !(n.effect.patch.map Prod.fst).contains k) &&
    ((n.key == "决战准备" && n.point == 90 && sameE g (empty Flow.skip) &&
        containsWrite n.effect.patch "answered" clear) ||
     (n.key == "判定" && n.point == 92 && sameE g (empty Flow.judged) &&
        containsWrite n.effect.patch "answered" insertKey))
  | .jump "判定" => n.key == "答题"
  | _ => true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem incoming : program.nodes.all (fun n =>
    n.effect.exits.all (fun e => route n e.1 (target e.2))) = true := by decide +kernel

theorem arrived {lib s env tail out k n g} (m : n ∈ program.nodes)
    (e : (g,out) ∈ n.effect.exits)
    (landed : Machine.transfer lib s env tail out = .ok (pcAt k)) :
    route n g (.jump k) = true := by
  have safe : route n g (target out) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp incoming n m) (g,out) e
  match out with
  | .push (.unit ⟨_,[]⟩) => cases landed; exact safe
  | .endGame _ =>
    rw [Machine.transfer] at landed
    obtain ⟨_,_,h⟩ := ok_bind landed
    obtain ⟨seats,_,h⟩ := ok_bind h
    cases seats <;> cases h
  | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => contradiction

end Rule.Finale.Answers
