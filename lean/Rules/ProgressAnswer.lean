import Rules.AnswerEdge
namespace Rule.Finale
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting Round Rule.Progress Agree
namespace Answers

theorem judgement {s env out} (full : Complete program.schema (snapshot s))
    (eligible : Eligible s)
    (guard : eval program.library (scene s 92) env (empty Flow.judged) = .ok (.b true))
    (marked : eval program.library (scene s 92) env insertKey = .ok out) :
    ∃ t q key role, keyList (scene s 92) = .ok (.many .seq t q) ∧
      eval program.library (scene s 92) env Flow.answer = .ok (.pair key role) ∧
      out = .many .seq key.ty (key::solved s) ∧ remaining q (key::solved s) ≠ [] := by
  have check := marked
  rw [insertKey,eval.eq_9] at check
  obtain ⟨a,ans,_⟩ := ok_bind check
  obtain ⟨right,more⟩ := continuation full eligible ans guard
  rw [insertKey,record_right ans] at marked
  have past := held full (by decide : 92 ∈ [90,91,92])
  obtain ⟨key,role,rfl,record⟩ := recorded past right marked
  obtain ⟨_,_,keys,remains⟩ := left_at past more
  exact ⟨_,_,key,role,keys,ans,record,remains⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem previous {s t l} (full : Complete program.schema (snapshot s))
    (edge : step program s l = .ok t) (pc : t.pc = pcAt "答题")
    (eligible : Eligible t) : available t ∧
      (s.pc = pcAt "判定" → ∃ q k key role env, table s = .ok (.many .seq k q) ∧ table t = table s ∧
        eval program.library (scene s 92) env Flow.answer = .ok (.pair key role) ∧
        solved t = key::solved s) := by
  obtain ⟨n,norm,_,exec⟩ := edge_iff.mp edge
  obtain ⟨frame,source,mem,key,_⟩ := normalized_offer norm
  obtain ⟨row,g,out,bound,hit,cond,land⟩ := taken_exit exec
  rw [pc] at land
  have info := arrived mem hit land
  change (n.node.effect.pre.isEmpty &&
    ("eligible"::fixed).all (fun k => !(n.node.effect.patch.map Prod.fst).contains k) &&
    ((n.node.key == "决战准备" && n.node.point == 90 && sameE g (empty Flow.skip) &&
        containsWrite n.node.effect.patch "answered" clear) ||
     (n.node.key == "判定" && n.node.point == 92 && sameE g (empty Flow.judged) &&
        containsWrite n.node.effect.patch "answered" insertKey))) = true at info
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.isEmpty_iff,List.all_eq_true,
    Bool.not_eq_true'] at info
  obtain ⟨⟨pre,saved⟩,cases⟩ := info
  have keep (k : String) (h : k ∈ "eligible"::fixed) : t.now.lookup k = s.now.lookup k :=
    untouched exec (by rw [pre,List.nil_append]; simpa using saved k h)
  have prior : Eligible s := by
    intro u found
    exact eligible u ((keep _ (by simp)).trans found)
  have stable : ∀ k ∈ fixed, s.now.lookup k = t.now.lookup k :=
    fun k h => (keep k (List.mem_cons_of_mem _ h)).symm
  rcases cases with ⟨⟨⟨name,pt⟩,test⟩,patch⟩|⟨⟨⟨_,pt⟩,test⟩,patch⟩
  · rw [sameE_eq test,pt] at cond
    obtain ⟨u,e,look⟩ := simple_lookup exec bound pre (containsWrite_mem patch)
    rw [clear,E.empty,eval.eq_1] at e
    cases e
    obtain ⟨_,q,keys,live⟩ := starts_live full prior cond
    rw [key_move (by decide : 90 ∈ [90,91,92]) stable] at keys
    refine ⟨⟨_,_,keys,?_⟩,?_⟩
    · have nil : solved t = [] := by simp [solved,Invariant.items,look]
      have same : remaining q [] = q := by simp [remaining]
      rw [nil,same]; exact live
    intro atJudge
    rw [atJudge] at source
    have eq : "判定" = n.node.key :=
      (congrArg Control.Frame.address (Control.Work.run.inj (Control.Cursor.live.inj source).1)).trans key.symm
    exact False.elim ((by decide : "判定" ≠ "决战准备") (eq.trans name))
  · rw [sameE_eq test,pt] at cond
    obtain ⟨u,e,look⟩ := simple_lookup exec bound pre (containsWrite_mem patch)
    rw [pt] at e
    obtain ⟨ty,qs,x,role,keys,answer,rfl,live⟩ := judgement full prior cond e
    have old := (key_move (s := s) (t := s) (by decide : 92 ∈ [90,91,92]) (fun _ _ => rfl)).symm.trans keys
    have new := (key_move (by decide : 92 ∈ [90,91,92]) stable).symm.trans keys
    have solvedEq : solved t = x::solved s := by simp [solved,Invariant.items,look]
    exact ⟨⟨_,_,new,by rw [solvedEq]; exact live⟩,
      fun _ => ⟨_,_,_,_,_,old,new.trans old.symm,answer,solvedEq⟩⟩

end Answers

theorem answer_progress {c first s} (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first)
    (reachable : Reach program first s) (pc : s.pc = pcAt "答题")
    (eligible : ∀ t, s.now.lookup "eligible" ≠ some (.many .seq t [])) : Safety.Progress program s := by
  apply Answers.live_menu verified (Invariant.reachable_layout init reachable).1 pc eligible
  cases reachable with
  | initial =>
    rw [(initial_control init).2] at pc
    exact False.elim ((by decide : "首队长" ≠ "答题")
      (congrArg Control.Frame.address (Control.Work.run.inj (Control.Cursor.live.inj pc).1)))
  | extend prev edge => exact (Answers.previous (Invariant.reachable_layout init prev).1 edge pc eligible).1

end Rule.Finale
