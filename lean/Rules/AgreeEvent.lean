import Rules.AgreeCheck
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting
open Round

theorem grouped_subst {lib lib' s s' env env' src src'}
    (same : eval lib s env src = eval lib' s' env' src') :
    eval lib s env (Event.allMoves (Joint.payloads Event.impactT src)) =
    eval lib' s' env' (Event.allMoves (Joint.payloads Event.impactT src')) := by
  unfold Event.allMoves Event.projectAll Joint.payloads collect
  apply flat_subst
  · apply flat_subst same
    intro x prev
    simp only [v,E.one,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,beq_self_eq_true]
  intro x prev
  change eval _ _ _ (v "并项").second.second.first = eval _ _ _ (v "并项").second.second.first
  simp only [v,E.second,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,beq_self_eq_true]

def eventLib : Library := ((locate "G8.组合" program.library).map Prod.snd).getD []
set_option maxRecDepth 10000 in
theorem actual_table : locate "G8.组合" program.library = some (Event.table,eventLib) := by rfl
set_option maxRecDepth 10000 in
theorem event_link : checkLink eventLib := ⟨_,_,rfl,rfl,rfl⟩

theorem event_pick {lib s env q xs}
    (pick : q = Joint.first Event.impactT Event.all ∨ q = Event.selectedItems)
    (chosen : eval lib s env q = .ok xs) :
    xs = .many .seq Event.partT [] ∨ ∃ rows, eval lib s env Event.all = .ok rows ∧ Has xs rows := by
  rcases pick with rfl|rfl
  · exact picked chosen
  · unfold Event.selectedItems Joint.selected at chosen
    rcases picked (t := Event.impactT) chosen with no|⟨_,e,m⟩
    · exact .inl no
    obtain ⟨_,_,src,here,_⟩ := kept e m
    exact .inr ⟨_,src,here⟩

theorem event_moves {s env q xs s' env' ys}
    (pick : q = Joint.first Event.impactT Event.all ∨ q = Event.selectedItems)
    (selected : eval program.library s env q = .ok xs)
    (computed : eval program.library s' env' (Event.allMoves (Joint.payloads Event.impactT (.lit xs))) =
      .ok (.many .seq locT ys)) : Consistent ys := by
  rcases event_pick pick selected with rfl|⟨_,table,m⟩
  · have zero : eval program.library s' env'
        (Event.allMoves (Joint.payloads Event.impactT (.lit (.many .seq Event.partT [])))) =
        .ok (.many .seq locT []) := by
      unfold Event.allMoves Event.projectAll Joint.payloads collect flat E.empty
      rw [eval.eq_8,eval.eq_8]
      simp only [eval.eq_1]
      rfl
    rw [zero] at computed
    cases computed
    simp [Consistent]
  · change eval program.library s env (expr "G8.组合") = _ at table
    rw [expr,eval.eq_9,actual_table] at table
    obtain ⟨a,_,e⟩ := ok_bind table
    change eval eventLib s [("_单位",a)] Event.table.body = _ at e
    unfold Event.table pureDef at e
    obtain ⟨_,prev,_,_,check⟩ := kept e m
    apply consistent_if_checked event_link check
    rw [← computed]
    apply grouped_subst
    rw [v,eval.eq_2,eval.eq_1]
    rfl

end Rule.Agree
