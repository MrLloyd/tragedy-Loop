import Rules.AgreeCheck
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting Round

def forceLib := program.library.drop 1
def combinations := Joint.product jointT fifthFactors
def compatibleRow := E.call "G2.相容" (jointMoves (v "五行"))
def forceBody := keep "五行" combinations (Joint.row jointT) compatibleRow

theorem force_table (s env) :
    eval program.library s env forcedTable = eval forceLib s [("_单位",.b true)] forceBody := by
  have hit : locate "G12.五强制" program.library =
    some (pureDef "G12.五强制" (Joint.tableT jointT) forceBody,forceLib) := by rfl
  rw [forcedTable,expr,eval.eq_9,hit,E.b,eval.eq_1]
  rfl

set_option maxRecDepth 10000 in
theorem force_link : checkLink forceLib := ⟨_,_,rfl,rfl,rfl⟩

theorem joint_subst {lib lib' s s' env env' src src'}
    (same : eval lib s env src = eval lib' s' env' src') :
    eval lib s env (jointMoves src) = eval lib' s' env' (jointMoves src') := by
  unfold jointMoves
  apply flat_subst same
  intro x prev
  simp only [jointData,v,E.second,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,beq_self_eq_true]

theorem selected_moves {s env xs s' env' ys asking}
    (selected : eval program.library s env (forcedChoice asking) = .ok xs)
    (held : eval program.library s' env' (f "jointChoice") = .ok xs)
    (computed : eval program.library s' env' (jointMoves (f "jointChoice")) =
      .ok (.many .seq locT ys)) : Consistent ys := by
  rcases chosen selected with rfl|⟨_,table,m⟩
  · rw [jointMoves,flat,eval.eq_8,held,E.empty,eval.eq_1] at computed
    cases computed
    simp [Consistent]
  · rw [force_table,forceBody] at table
    obtain ⟨_,prev,_,_,check⟩ := kept table m
    unfold compatibleRow at check
    apply consistent_if_checked force_link check
    rw [← computed]
    apply joint_subst
    rw [held,v,eval.eq_2]
    rfl

theorem force_moves {s t l} (edge : step program s l = .ok t)
    (pc : t.pc = pcAt "五提交") : Agreed t := by
  obtain ⟨n,norm,_,exec⟩ := edge_iff.mp edge
  obtain ⟨_,_,mem,_⟩ := normalized_offer norm
  obtain ⟨row,g,out,bound,hit,_,land⟩ := taken_exit exec
  rw [pc] at land
  have info := landing mem hit land
  change (n.node.point == 33 && containsWrite n.node.effect.patch "moves" (jointMoves (f "jointChoice")) &&
      (containsWrite n.node.effect.pre "jointChoice" (forcedChoice false) ||
        containsWrite n.node.effect.pre "jointChoice" (forcedChoice true))) = true at info
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at info
  obtain ⟨⟨pt,write⟩,sel⟩ := info
  have preItem : ∃ asking, ("jointChoice",forcedChoice asking) ∈ n.node.effect.pre := by
    rcases sel with a|a
    · exact ⟨false,containsWrite_mem a⟩
    · exact ⟨true,containsWrite_mem a⟩
  obtain ⟨ask,m⟩ := preItem
  intro ys look
  obtain ⟨_,mid,_,pre,inst,run,w⟩ := commit_lookup exec bound (containsWrite_mem write)
  rw [look] at w
  cases w
  obtain ⟨x,e,member⟩ := written_eval (p := program) (n := n.node) (s := snapshot s)
    (env := row ++ n.env) pre m
  have here := install_present inst member
  have access : grant program.schema n.node.point .now "jointChoice" = some (Joint.row jointT) := by
    rw [pt]; decide +kernel
  have present : (restrict program.schema n.node.point mid).now.lookup "jointChoice" = some x := by
    simp only [restrict,visible_lookup access,here]
  exact selected_moves e (field_now present) run

theorem consistent_round_moves {c first s k} (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first)
    (reachable : Reach program first s) (pc : s.pc = pcAt k)
    (keys : k ∈ ["方向提交","五提交","任意提交"]) : Agreed s := by
  by_cases fifth : k = "五提交"
  · subst k
    cases reachable with
    | initial =>
      rw [(Finale.initial_control init).2] at pc
      exact False.elim ((by decide : "首队长" ≠ "五提交") (congrArg Control.Frame.address
        (Control.Work.run.inj (Control.Cursor.live.inj pc).1)))
    | extend prev edge => exact force_moves edge pc
  · exact choice_reached verified init reachable pc (by simpa [fifth] using keys)

end Rule.Agree
