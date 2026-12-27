import Rules.EventProgressEnd
import Rules.EventProgressIsolate

namespace Rule.Event.Evidence
open Casting Space.Cost Space.Safety Machine Deal.Evidence

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

theorem chosen_moves {s n l u i}
    (exec : execute Round.program s n l = .ok u)
    (member : n.node ∈ Round.program.nodes)
    (key : n.node.key = address "七段" i) (hi : i < stageCount) : Agreed u := by
  obtain ⟨pt,patch,q,pre,selection⟩ := choice_data member key hi
  obtain ⟨env,_,bind,_⟩ := executed_event exec
  have hw : ("moves",allMoves chosenItems) ∈ n.node.effect.patch := by
    rw [patch]; exact List.mem_iff_getElem?.mpr ⟨8,rfl⟩
  obtain ⟨before,mid,after,write,installed,computed,read⟩ := commit_lookup exec bind hw
  have sel : ("eventSelected",q) ∈ n.node.effect.pre := by rw [pre]; exact List.mem_cons_self ..
  obtain ⟨parts,picked,mem⟩ := written_eval (p := Round.program) (n := n.node)
    (s := snapshot s) (env := env ++ n.env) write sel
  let snap := restrict Round.program.schema n.node.point mid
  have cached : snap.now.lookup "eventSelected" = some parts := by
    rw [show snap = restrict Round.program.schema 310 mid by rw [← pt],restrict,
      visible_lookup selected_granted]
    exact install_present installed mem
  have lit : eval Round.program.library snap (env ++ n.env) (.lit parts) =
      eval Round.program.library snap (env ++ n.env) frozen := by
    rw [eval.eq_1,frozen,field_now cached]
    rfl
  intro ys actual
  rw [actual] at read
  cases read
  have known := (Agree.grouped_subst lit).trans computed
  rcases selection with ordinary|rfl
  · exact Agree.event_moves ordinary picked known
  · exact Routes.isolate_moves picked known

theorem reachable_moves {c first s i}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s)
    (pc : s.pc = pcAt (address "七提交" i)) (hi : i < stageCount) : Agreed s := by
  cases reachable with
  | initial =>
    have start := (Finale.initial_control init).2
    have eq : "首队长" = address "七提交" i := by
      exact congrArg Control.Frame.address
        (Control.Work.run.inj (Control.Cursor.live.inj (start.symm.trans pc)).1)
    have kinds := congrArg visit eq
    rw [(visits i hi).2] at kinds
    contradiction
  | extend _ edge =>
    obtain ⟨n,norm,_,exec⟩ := edge_iff.mp edge
    obtain ⟨_,_,mem,_⟩ := normalized_offer norm
    obtain ⟨g,out,env,hit,land⟩ := exit_used exec
    rw [pc] at land
    have valid := arc_source mem hit land
    rw [(visits i hi).2] at valid
    simp only [sourceOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
    exact chosen_moves exec mem valid.2 hi

end Rule.Event.Evidence
