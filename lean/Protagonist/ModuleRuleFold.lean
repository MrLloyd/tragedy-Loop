import Protagonist.ModuleEvaluate

/-! 从实际成功的 collect 与 keep 取回源序列及所有入选依据。
    右侧有序累积，不要求目录外的输入能够求值。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Casting Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
set_option maxRecDepth 17000
set_option maxHeartbeats 1300000

def NonEmpty (v : V) := ∃ x, Has x v

variable {lib : Library} {snap : Snapshot} {env : Row}
  {name : String} {t u : Ty} {src test body : E} {xs : List V} {out x : V}

theorem has_many {k ys} : Has x (.many k t ys) ↔ x ∈ ys := by
  constructor
  · rintro ⟨_,_,_,eq,m⟩;cases eq;exact m
  · exact fun m => ⟨_,_,_,rfl,m⟩

theorem nonempty_many {k ys} : NonEmpty (.many k t ys) ↔ ys ≠ [] := by
  simp only [NonEmpty,has_many]
  cases ys <;> simp

theorem cat_nonempty {l r : E} {a b}
    (left : eval lib snap env l = .ok a) (right : eval lib snap env r = .ok b)
    (run : eval lib snap env (l.cat r) = .ok out) :
    NonEmpty out ↔ NonEmpty a ∨ NonEmpty b := by
  constructor
  · rintro ⟨x,m⟩
    rcases Agree.from_cat run m with ⟨_,seen,h⟩|⟨_,seen,h⟩
    · cases Except.ok.inj (seen.symm.trans left);exact .inl ⟨_,h⟩
    · cases Except.ok.inj (seen.symm.trans right);exact .inr ⟨_,h⟩
  · rintro (⟨x,m⟩|⟨x,m⟩)
    · exact ⟨_,cat_left run (fun _ e => Except.ok.inj (left.symm.trans e) ▸ m)⟩
    · exact ⟨_,cat_right run (fun _ e => Except.ok.inj (right.symm.trans e) ▸ m)⟩

theorem collect_size (ne : "累计." ++ name ≠ name)
    (vs : List V) (run : xs.foldlM
      (iter lib snap env name ((acc name).cat (.one .seq body))) (.many .seq u vs) = .ok out) :
    ∃ ys, out = .many .seq u ys ∧ ys.length = vs.length + xs.length := by
  induction xs generalizing vs with
  | nil => cases run;exact ⟨_,rfl,by simp⟩
  | cons y ys ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨next,first,rest⟩ := ok_bind run
    rw [iter,E.cat,eval.eq_5] at first
    obtain ⟨_,a,h⟩ := ok_bind first
    obtain ⟨_,b,finish⟩ := ok_bind h
    simp only [acc,v,eval.eq_2,List.lookup_cons,show ("累计." ++ name == name) = false by simp [ne],
      beq_self_eq_true,need] at a
    cases a
    rw [E.one,eval.eq_4] at b
    obtain ⟨v,_,b⟩ := ok_bind b
    cases b;cases finish
    obtain ⟨rs,eq,n⟩ := ih (vs ++ [v]) rest
    refine ⟨_,eq,?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil] at n ⊢
    omega

theorem collected (ne : "累计." ++ name ≠ name)
    (run : eval lib snap env (collect name src u body) = .ok out) :
    ∃ ty rows, eval lib snap env src = .ok (.many .seq ty rows) ∧
      (NonEmpty out ↔ rows ≠ []) := by
  rw [collect,flat,eval.eq_8] at run
  obtain ⟨input,read,step⟩ := ok_bind run
  cases input <;> try contradiction
  rename_i k ty rows
  cases k <;> try contradiction
  refine ⟨_,_,read,?_⟩
  change (do let z ← eval lib snap env (E.empty .seq u)
             rows.foldlM (iter lib snap env name ((acc name).cat (.one .seq body))) z) = _ at step
  rw [E.empty,eval.eq_1] at step
  obtain ⟨ys,rfl,n⟩ := collect_size (xs:=rows) (u:=u) (lib:=lib) (snap:=snap) (env:=env)
    (body:=body) ne [] step
  rw [nonempty_many,List.ne_nil_iff_length_pos,List.ne_nil_iff_length_pos]
  simp [n]

theorem kept {item : V}
    (read : eval lib snap env src = .ok (.many .seq t xs))
    (free : SameBatch.avoids ("累计." ++ name) test = true)
    (run : eval lib snap env (keep name src t test) = .ok out) :
    Has item out ↔ item ∈ xs ∧ eval lib snap ((name,item)::env) test = .ok (.b true) := by
  constructor
  · intro m
    obtain ⟨_,x,prev,vs,r,h,part,got⟩ := Ledger.Power.flat_member run m
    cases Except.ok.inj (r.symm.trans read)
    rcases or_cond part with ⟨cond,one⟩|⟨_,none⟩
    · rw [E.one,eval.eq_4,v,eval.eq_2] at one
      simp only [List.lookup_cons_self,need,Bind.bind,Except.bind,Unary.apply] at one
      cases one
      cases List.mem_singleton.mp (has_many.mp got)
      exact ⟨has_many.mp h,(SameBatch.omission lib snap _ prev env test free [(name,item)]).symm.trans cond⟩
    · rw [E.empty,eval.eq_1] at none
      cases none
      exact False.elim (List.not_mem_nil (has_many.mp got))
  · rintro ⟨m,yes⟩
    apply flat_has run read _ m
    intro prev next step
    have ok := (SameBatch.omission lib snap _ prev env test free [(name,item)]).trans yes
    rw [List.singleton_append] at ok
    rw [Death.eval_cond ok,if_pos rfl,E.one,eval.eq_4,v,eval.eq_2] at step
    simp only [List.lookup_cons_self,need,Bind.bind,Except.bind,Unary.apply] at step
    cases step
    exact ⟨_,_,_,rfl,List.mem_cons_self⟩

end Joint.ModuleSupport.Origin
