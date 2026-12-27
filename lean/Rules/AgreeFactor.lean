import Rules.AgreeItem
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting Round

def flee : E :=
  match fifthFactors with
  | .bin .append _ (.fold _ _ _ _ (.bin .append (.bin .append _
      (.bin .append (.cond _ (.un _ (.bind _ xs _)) _) _)) _)) => xs
  | _ => .b false

def firstDest (lib : Library) (s : Snapshot) (env : Row) (x : V) :=
  ∃ a b t y ys, x = .pair a b ∧ eval lib s (("五源",a)::env) flee = .ok (.many .seq t (y::ys)) ∧
    carries y [.pair a b]

theorem functional {lib s env a b c}
    (h : firstDest lib s env (.pair a b)) (k : firstDest lib s env (.pair a c)) : b = c := by
  obtain ⟨_,_,_,_,_,eq,e,one⟩ := h
  obtain ⟨_,_,_,_,_,eq',e',two⟩ := k
  cases eq
  cases eq'
  rw [e] at e'
  cases e'
  exact (V.pair.inj (List.cons.inj (unique_carried one two)).1).2

theorem flee_one {lib s env a prev t y ys}
    (run : eval lib s (("五源",a)::("先前组",prev)::env) flee = .ok (.many .seq t (y::ys))) :
    suitable (firstDest lib s env) y := by
  have bare : eval lib s (("五源",a)::env) flee = .ok (.many .seq t (y::ys)) :=
    (SameBatch.omission lib s "先前组" prev env flee (by decide +kernel) [("五源",a)]).symm.trans run
  have full := bare
  unfold flee fifthFactors at full
  obtain ⟨_,_,_,_,eq,_,back⟩ := flat_trace full
  cases eq
  obtain ⟨_,_,_,⟨_,_,_,inside⟩,mem⟩ := back y (List.mem_cons_self ..)
  unfold collect at inside
  obtain ⟨_,_,_,_,eq,_,more⟩ := flat_trace inside
  cases eq
  obtain ⟨_,_,_,⟨_,_,_,single⟩,here⟩ := more y mem
  have term := one_run single (show Has y _ from ⟨_,_,_,rfl,here⟩)
  unfold Joint.choice Joint.partOf effect at term
  obtain ⟨_,hit,carry⟩ := part_result term
  rw [Flow.grantOne,E.one,eval.eq_4] at hit
  obtain ⟨_,e,endEq⟩ := ok_bind hit
  obtain ⟨_,b,found,_,rfl⟩ := pair_run e
  simp [v,eval.eq_2,List.lookup_cons,need] at found
  subst_vars
  cases endEq
  have eq := carry _ _ rfl
  refine ⟨_,eq,?_⟩
  intro x m
  rw [List.mem_singleton] at m
  exact ⟨_,_,_,_,_,m,bare,eq⟩

theorem flat_seq {lib s env name src t body out}
    (run : eval lib s env (flat name src t body) = .ok out) :
    ∃ u xs, out = .many .seq u xs := by
  obtain ⟨_,_,_,_,e,_⟩ := flat_trace run
  exact ⟨_,_,e⟩

def defaultPart := Joint.sure (args0.pair (effect (adds := Stock.noCounts)))
def factor (flag xs : E) := Joint.group jointT flag (Joint.optionalEmpty xs defaultPart)
def GoodFactors (P : V → Prop) (lib : Library) (s : Snapshot) (env : Row) (e : E) :=
  ∀ {r z}, eval lib s env e = .ok r → Has z r → OneGood (suitable P) z

theorem factor_good {P lib s env flag src}
    (seq : ∀ {v}, eval lib s env src = .ok v → ∃ t xs, v = .many .seq t xs)
    (first : ∀ {t y ys}, eval lib s env src = .ok (.many .seq t (y::ys)) → suitable P y) :
    GoodFactors P lib s env (factor flag src) := by
  intro r z run mem
  rw [factor,Joint.group,eval.eq_6] at run
  obtain ⟨_,_,k⟩ := ok_bind run
  split at k <;> try contradiction
  split at k
  · have opts := one_run k mem
    rw [Joint.optionalEmpty,eval.eq_7] at opts
    obtain ⟨u,e,body⟩ := ok_bind opts
    obtain ⟨t,xs,rfl⟩ := seq e
    cases xs with
    | nil =>
      have single : eval lib s (("参数列",.many .seq t [])::env) (E.one .seq defaultPart) = .ok z := by
        simpa [empty,E.eq,E.size,E.n,v,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,
          List.lookup_cons,need,Unary.apply,Binary.apply,Bind.bind,Except.bind,Except.pure,Pure.pure] using body
      rw [E.one,eval.eq_4] at single
      obtain ⟨_,made,p⟩ := ok_bind single
      cases p
      unfold defaultPart Joint.sure Joint.partOf effect at made
      exact ⟨_,_,rfl,_,List.mem_cons_self ..,[],still made,by simp⟩
    | cons y ys =>
      have here : V.many .seq t (y::ys) = z := by
        simpa [empty,E.eq,E.size,E.n,v,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,
          List.lookup_cons,need,Unary.apply,Binary.apply,Bind.bind,Except.bind,Except.pure,Pure.pure] using body
      exact ⟨_,_,here.symm,_,List.mem_cons_self ..,first e⟩
  · rw [E.empty,eval.eq_1] at k
    cases k
    obtain ⟨_,_,_,eq,m⟩ := mem
    cases eq
    contradiction

end Rule.Agree
