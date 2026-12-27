import Rules.Reachability
import Rules.EventProgressBounds

namespace Rule.Agree
open Casting Deal Deal.Evidence Machine Space Space.Cost Space.Safety Round Invariant

def simple : E → Bool
  | .lit (.many .seq _ []) => true
  | .field .now "moves" => true
  | .cond _ l r => simple l && simple r
  | e => sameE e actMoves

theorem simple_ok {env snap e ys} (ok : simple e = true)
    (prior : ∀ xs, snap.now.lookup "moves" = some (.many .seq locT xs) → Consistent xs)
    (run : eval program.library snap env e = .ok (.many .seq locT ys)) : Consistent ys := by
  induction e using simple.induct with
  | case1 =>
    rw [eval.eq_1] at run; cases run; simp [Consistent]
  | case2 =>
    rw [eval.eq_3,readAt] at run
    apply prior
    cases h : snap.now.lookup "moves" <;> rw [h] at run <;> cases run
    rfl
  | case3 c l r ih ig =>
    rw [simple,Bool.and_eq_true] at ok
    rw [eval.eq_6] at run
    obtain ⟨_,_,h⟩ := ok_bind run
    split at h <;> try contradiction
    split at h
    · exact ih ok.1 h
    · exact ig ok.2 h
  | case4 e h =>
    rw [simple] at ok
    all_goals first | contradiction | assumption | rw [sameE_eq ok] at run; exact act_consistent run

def submitKeys := Progress.roundSubmits ++ ["友好提交"] ++ Progress.eventSubmits
def submits : Target → Bool
  | .jump k => submitKeys.contains k
  | _ => false

def node (n : Node) :=
  let after := n.effect.patch
  let pre := n.effect.pre
  (!(((pre ++ after).map Prod.fst).contains "moves")) ||
    (!((after.map Prod.fst).contains "moves") && containsWrite pre "moves" noMoves) ||
    (!((pre.map Prod.fst).contains "moves") &&
      after.any (fun w => w.1 == "moves" && simple w.2) &&
      (grant program.schema n.point .now "moves").isSome) ||
    n.effect.exits.all (fun e => submits (target e.2))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem all_nodes : program.nodes.all node = true := by decide +kernel

theorem committed {c first s k} (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first s) (pc : s.pc = pcAt k) (mem : k ∈ submitKeys) : Agreed s := by
  simp only [submitKeys,List.mem_append,List.mem_singleton] at mem
  rcases mem with (round | rfl) | event
  · exact consistent_round_moves installed_verify init reach pc round
  · exact Friendly.Evidence.consistent_moves installed_verify init reach pc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp event
  exact Event.Evidence.reachable_moves init reach pc (by
    rw [Event.catalogue_checked.2.2.2.2.1]; exact List.mem_range.mp hi)

end Rule.Agree
