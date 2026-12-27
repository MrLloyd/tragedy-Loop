import Rules.AgreeExit
import Rules.DealSafetyReach
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting
open Round

theorem actual_motion {s env t xs} (verified : verify program = .ok ())
    (run : eval program.library s env (expr "G6.移动") = .ok (.many .seq t xs)) : Consistent xs := by
  have node := fixture (placeAt "后手放置" "放置0" "3" (seat "J")) (List.mem_cons_self ..)
  have link : Linked program.library "G6.移动" "_单位" motion := by
    refine registered (d := pureDef "G6.移动" (seqT locT) motion) verified node ?_
    apply List.mem_append_right
    apply List.mem_append_right
    apply List.mem_append_left
    unfold Deal.roots
    have row : pureDef "G6.移动" (seqT locT) motion ∈ actionRoots := List.mem_cons_self ..
    repeat' first | exact List.mem_append_right _ row | apply List.mem_append_left
  obtain ⟨rest,eq⟩ := applied (env := env) (s := s) (x := .b true) (a := .b true) link (by
    rw [E.b,eval.eq_1]; rfl)
  rw [expr,eq] at run
  exact motion_consistent run

theorem act_fixed (lib s u env) :
    eval lib s env isAct = eval lib u env isAct := by
  simp only [isAct,Flow.x,E.first,E.eq,v,txt,E.key,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5]

theorem choice_moves {s t l k} (verified : verify program = .ok ())
    (edge : step program s l = .ok t) (pc : t.pc = pcAt k)
    (keys : k ∈ ["方向提交","任意提交"]) : Agreed t := by
  obtain ⟨n,norm,_,exec⟩ := edge_iff.mp edge
  obtain ⟨_,_,mem,_⟩ := normalized_offer norm
  obtain ⟨row,g,out,bound,hit,cond,land⟩ := taken_exit exec
  rw [pc] at land
  have info := landing mem hit land
  intro xs look
  simp only [List.mem_cons,List.not_mem_nil,or_false] at keys
  rcases keys with rfl|rfl
  · change containsWrite _ "moves" (expr "G6.移动") = true at info
    obtain ⟨_,_,_,_,_,run,w⟩ := commit_lookup exec bound (containsWrite_mem info)
    rw [look] at w
    cases w
    exact actual_motion verified run
  · change (sameE g isAct && containsWrite n.node.effect.patch "moves" guardedMoves) = true at info
    obtain ⟨guard,write⟩ := Bool.and_eq_true _ _ |>.mp info
    obtain ⟨_,mid,_,_,_,run,w⟩ := commit_lookup exec bound (containsWrite_mem write)
    rw [look] at w
    cases w
    rw [sameE_eq guard,act_fixed _ _ (restrict program.schema n.node.point mid)] at cond
    rw [guardedMoves,eval.eq_6,cond] at run
    exact act_consistent (s := restrict program.schema n.node.point mid) (env := row ++ n.env) run

theorem choice_reached {c first s k} (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first)
    (reachable : Reach program first s) (pc : s.pc = pcAt k)
    (keys : k ∈ ["方向提交","任意提交"]) : Agreed s := by
  cases reachable with
  | initial =>
    rw [(Finale.initial_control init).2] at pc
    cases pc
    simp at keys
  | extend prev edge => exact choice_moves verified edge pc keys

end Rule.Agree
