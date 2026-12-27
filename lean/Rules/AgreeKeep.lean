import Rules.AgreeReach
import Rules.ProgressFlat
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting
open Round

theorem kept {lib s env name src t test out x}
    (run : eval lib s env (keep name src t test) = .ok out)
    (mem : Has x out) :
    ∃ rows prev, eval lib s env src = .ok rows ∧ Has x rows ∧
      eval lib s ((name,x)::("累计." ++ name,prev)::env) test = .ok (.b true) := by
  unfold keep at run
  obtain ⟨a,xs,ys,e,rfl,_,back⟩ := flat_trace run
  obtain ⟨_,_,_,eq,h⟩ := mem
  cases eq
  obtain ⟨z,m,vs,⟨prev,_,_,cond⟩,here⟩ := back x h
  rw [eval.eq_6] at cond
  obtain ⟨_,guard,k⟩ := ok_bind cond
  split at k <;> try contradiction
  split at k
  · rename_i yes
    rw [E.one,eval.eq_4] at k
    obtain ⟨_,hit,endEq⟩ := ok_bind k
    simp only [v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Except.ok.injEq] at hit
    cases hit
    cases endEq
    rw [List.mem_singleton] at here
    subst x
    rw [yes] at guard
    exact ⟨_,prev,e,⟨_,_,_,rfl,m⟩,guard⟩
  · rw [E.empty,eval.eq_1] at k
    cases k
    contradiction

theorem picked {lib s env t src u}
    (run : eval lib s env (Joint.first t src) = .ok u) :
    u = .many .seq (Joint.part t) [] ∨ ∃ rows, eval lib s env src = .ok rows ∧ Has u rows := by
  rw [Joint.first,Casting.get,eval.eq_5] at run
  obtain ⟨_,idx,rest⟩ := ok_bind run
  rw [E.empty,eval.eq_1] at rest
  obtain ⟨_,e,final⟩ := ok_bind rest
  cases e
  rw [nth,eval.eq_5] at idx
  obtain ⟨rows,val,idx⟩ := ok_bind idx
  rw [E.n,eval.eq_1] at idx
  obtain ⟨_,e,h⟩ := ok_bind idx
  cases e
  cases rows <;> try contradiction
  rename_i k typ xs
  cases k <;> try contradiction
  cases xs with
  | nil => cases h; cases final; exact .inl rfl
  | cons x xs =>
    cases h
    cases final
    exact .inr ⟨_,val,⟨_,_,_,rfl,List.mem_cons_self ..⟩⟩

theorem chosen {s env u asking}
    (run : eval program.library s env (forcedChoice asking) = .ok u) :
    u = .many .seq (Joint.part jointT) [] ∨ ∃ rows, eval program.library s env forcedTable = .ok rows ∧ Has u rows := by
  cases asking
  · exact picked run
  · unfold forcedChoice Joint.selected at run
    simp only [if_true] at run
    rcases picked (t := jointT) run with no|⟨_,e,m⟩
    · exact .inl no
    obtain ⟨_,_,src,here,_⟩ := kept e m
    exact .inr ⟨_,src,here⟩

end Rule.Agree
