import Rules.AgreeAct
import Space.SafetyCompare
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting
open Round

private theorem keeps_true {α : Type} {f : α → Result Bool} {xs acc out : List α}
    (h : List.filterAuxM f xs acc = .ok out) :
    ∀ x ∈ out, f x = .ok true ∨ x ∈ acc := by
  induction xs generalizing acc with
  | nil => cases h; exact fun _ m => .inr m
  | cons a xs ih =>
    rw [List.filterAuxM] at h
    obtain ⟨b,one,rest⟩ := ok_bind h
    intro x hx
    have seen := ih rest x hx
    cases b
    · exact seen
    · change f x = .ok true ∨ x ∈ a::acc at seen
      rcases seen with ok|more
      · exact .inl ok
      rcases List.mem_cons.mp more with rfl|more
      · exact .inl one
      exact .inr more

theorem kept_true {α : Type} {f : α → Result Bool} {xs out : List α}
    (h : xs.filterM f = .ok out) {x : α} (mem : x ∈ out) : f x = .ok true := by
  unfold List.filterM at h
  obtain ⟨res,ok,rev⟩ := ok_bind h
  change Except.ok res.reverse = Except.ok out at rev
  cases rev
  exact (keeps_true ok x (List.mem_reverse.mp mem)).resolve_right (by simp)

theorem taken_exit {p s n l u} (run : execute p s n l = .ok u) :
    ∃ row g out, bindValues n.binding l.values = .ok row ∧ (g,out) ∈ n.node.effect.exits ∧
      eval p.library (restrict p.schema n.node.point (snapshot s)) (row ++ n.env) g = .ok (.b true) ∧
      Machine.transfer p.library (restrict p.schema n.node.point (snapshot s)) (row ++ n.env)
        n.tail out = .ok u.pc := by
  unfold execute at run
  obtain ⟨_,bound,h⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,_,h⟩ := ok_bind h
  obtain ⟨_,filtered,h⟩ := ok_bind h
  obtain ⟨⟨g,exit⟩,single,h⟩ := ok_bind h
  obtain ⟨pc,transferEq,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  cases h
  refine ⟨_,g,exit,bound,filter_subset filtered (unique_mem single),?_,transferEq⟩
  obtain ⟨v,e,t⟩ := ok_bind (kept_true filtered (unique_mem single))
  cases v <;> cases t
  exact e

def containsWrite (p : List (String × E)) (k : String) (e : E) : Bool :=
  p.any (fun w => w.1 == k && sameE w.2 e)

theorem containsWrite_mem {p k e} (h : containsWrite p k e = true) : (k,e) ∈ p := by
  obtain ⟨⟨a,b⟩,mem,test⟩ := List.any_eq_true.mp h
  obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp test
  cases (show a = k from eq_of_beq x)
  cases (show b = e from sameE_eq y)
  exact mem

def guardedMoves := E.cond isAct actMoves (f "moves")
def forcedChoice (asking : Bool) :=
  if asking then Joint.selected jointT "强制" forcedTable Flow.x else Joint.first jointT forcedTable

def shape (n : Node) (g : E) : Target → Bool
  | .nested => false
  | .done => true
  | .jump "方向提交" => containsWrite n.effect.patch "moves" (expr "G6.移动")
  | .jump "任意提交" => sameE g isAct && containsWrite n.effect.patch "moves" guardedMoves
  | .jump "五提交" => n.point == 33 && containsWrite n.effect.patch "moves" (jointMoves (f "jointChoice")) &&
      (containsWrite n.effect.pre "jointChoice" (forcedChoice false) ||
        containsWrite n.effect.pre "jointChoice" (forcedChoice true))
  | .jump _ => true

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem incoming : program.nodes.all (fun n =>
    n.effect.exits.all (fun e => shape n e.1 (target e.2))) = true := by decide +kernel

theorem landing {lib s env tail out k n g} (m : n ∈ program.nodes)
    (e : (g,out) ∈ n.effect.exits)
    (landed : Machine.transfer lib s env tail out = .ok (pcAt k)) :
    shape n g (.jump k) = true := by
  have safe : shape n g (target out) = true :=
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

end Rule.Agree
