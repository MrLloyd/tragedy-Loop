import Rules.ProgressAnswer
import Rules.AgreeItem
namespace Rule.Finale.Answers
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting Round Rule.Progress

def Current (s : State) := ∃ t q k role, table s = .ok (.many .seq t q) ∧
    k ∈ remaining q (solved s) ∧ s.now.lookup "answer" = some (.just (.pair k role))

theorem menu_answer {s env t xs a} (full : Complete program.schema (snapshot s))
    (run : eval program.library (scene s 91) env menu = .ok (.many .seq t xs)) (inList : a ∈ xs) :
    ∃ b q k role, table s = .ok (.many .seq b q) ∧ k ∈ remaining q (solved s) ∧ a = .pair k role := by
  rw [entry,domain,eval.eq_7] at run
  obtain ⟨_,_,rest⟩ := ok_bind run
  obtain ⟨_,_,_,src,eq,_,back⟩ := flat_trace rest
  cases eq
  change eval answerLib _ _ todo = _ at src
  rw [outstanding] at src
  obtain ⟨_,_,keys,eq⟩ := open_inv (held full (by decide : 91 ∈ [90,91,92])) src
  cases eq
  obtain ⟨key,m,_,⟨_,_,_,inside⟩,mem⟩ := back a inList
  unfold collect at inside
  obtain ⟨_,_,_,_,eq,_,more⟩ := flat_trace inside
  cases eq
  obtain ⟨role,_,_,⟨_,_,_,single⟩,here⟩ := more a mem
  have h := Agree.one_run single (show Has a _ from ⟨_,_,_,rfl,here⟩)
  refine ⟨_,_,key,role,keys,m,?_⟩
  simp [v,E.pair,eval.eq_5,eval.eq_2,List.lookup_cons,need,Binary.apply,Bind.bind,Except.bind] at h
  exact h.symm

theorem select_answer {lib s env m dom bind vals}
    (run : bindOffer lib s env (.select locked menu) = .ok (m,dom,bind))
    (accepted : vals ∈ dom.enumerate) :
    ∃ t xs a, eval lib s env menu = .ok (.many .seq t xs) ∧ a ∈ xs ∧
      bindValues bind vals = .ok [("输入",a)] := by
  rw [bindOffer] at run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,src,h⟩ := ok_bind run
  split at h <;> try contradiction
  cases h
  change vals ∈ List.map (fun v => [v]) _ at accepted
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp accepted
  exact ⟨_,_,a,src,mem,rfl⟩

set_option maxRecDepth 12000 in
theorem selected {s t l} (full : Complete program.schema (snapshot s))
    (edge : step program s l = .ok t) (pc : t.pc = pcAt "判定") :
    Current t ∧ countLeft t = countLeft s := by
  obtain ⟨n,norm,inDomain,exec⟩ := edge_iff.mp edge
  obtain ⟨frame,source,mem,key,_,offer⟩ := normalized_offer norm
  obtain ⟨_,g,out,_,hit,_,land⟩ := Agree.taken_exit exec
  rw [pc] at land
  have name : n.node.key = "答题" := eq_of_beq (show (n.node.key == "答题") = true from arrived mem hit land)
  let node := Rule.Progress.row "答题" 0
  have only : rows "答题" = [node] := rfl
  have member : n.node ∈ rows "答题" := List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr name⟩
  rw [only,List.mem_singleton] at member
  rw [member] at offer
  have inside := (Domain.accepts_iff _ _).mp (Bool.and_eq_true_iff.mp
    ((accepts_iff _ _).mpr inDomain)).2
  obtain ⟨_,_,a,run,h,bound⟩ := select_answer (s := scene s 91) offer inside
  obtain ⟨_,_,k,r,keys,seen,rfl⟩ := menu_answer full run h
  obtain ⟨v,made,stored⟩ := simple_lookup exec bound (by rw [member]; rfl)
    (k := "answer") (x := .un .just Flow.x) (by rw [member]; exact List.mem_cons_self ..)
  rw [eval.eq_4,Flow.x,Casting.v,eval.eq_2] at made
  cases made
  have preserve (i : String) (inFixed : i ∈ "answered"::fixed) : t.now.lookup i = s.now.lookup i := by
    apply untouched exec
    rw [member]
    change i ∉ ["answer"]
    intro bad
    rw [List.mem_singleton] at bad
    subst i
    exact (by decide : "answer" ∉ "answered"::fixed) inFixed
  have stable : table t = table s :=
    key_move (by decide : 91 ∈ [90,91,92]) (fun i hi => preserve i (List.mem_cons_of_mem _ hi))
  have eq : solved t = solved s := by simp only [solved,Invariant.items,preserve "answered" (by simp)]
  exact ⟨⟨_,_,_,_,stable.trans keys,eq.symm ▸ seen,stored⟩,by simp only [countLeft,stable,eq]⟩

end Rule.Finale.Answers
