import Space.SafetyOps

namespace Rule.Space.Safety
open Cost

def Fits (env : Row) (types : Layout) :=
  ∀ k t, types.lookup k = some t → ∃ v, env.lookup k = some v ∧ Typed v t

theorem vacuous (env : Row) : Fits env [] := by
  intro k t hit
  contradiction

theorem extend {env types x a} (fit : Fits env types) (key : String) (typed : Typed x a) :
    Fits ((key,x)::env) ((key,a)::types) := by
  intro k t hit
  by_cases e : k = key
  · subst k
    simp at hit
    exact ⟨x,by simp,hit ▸ typed⟩
  · have ne : (k == key) = false := by simp [e]
    simp [List.lookup_cons,ne] at hit ⊢
    exact fit _ _ hit

def Readable (schema : Schema) (pt : Nat) (s : Snapshot) :=
  ∀ w k t, grant schema pt w k = some t → Returns (readAt s w k) t

def Calls (lib : Library) (s : Snapshot) :=
  ∀ k d ds, locate k lib = some (d,ds) → ∀ v, Typed v d.input →
    Returns (eval ds s [(d.arg,v)] d.body) d.output

theorem need_hit {α : Type} {q : Option α} {v e}
    (h : need e q = .ok v) : q = some v := by
  cases q <;> cases h
  rfl

theorem fold_returns {xs : List V} {a t} {f : V → V → Result V} {z}
    (source : Elements xs t) (init : Typed z a)
    (body : ∀ u v, Typed u a → Typed v t → Returns (f u v) a) :
    Returns (xs.foldlM f z) a := by
  induction xs generalizing z with
  | nil => exact ⟨z,rfl,init⟩
  | cons x xs ih =>
    obtain ⟨u,e,ok⟩ := body z x init (source _ (by simp))
    rw [List.foldlM_cons,e]
    exact ih (fun v hv => source v (by simp [hv])) ok

theorem infer_total {schema pt lib env types path e t s}
    (reads : Readable schema pt s) (calls : Calls lib s) (fits : Fits env types)
    (check : infer schema pt lib types path e = .ok t) : Returns (eval lib s env e) t := by
  induction e generalizing env types path t with
  | lit x =>
    rw [infer] at check
    simp only [Bind.bind,Except.bind,MonadExceptOf.throw,Pure.pure,Except.pure] at check
    split at check <;> try contradiction
    rename_i ok
    cases check
    rw [eval]
    exact ⟨_,rfl,rfl,by simpa using ok⟩
  | var name =>
    rw [infer] at check
    obtain ⟨x,found,ok⟩ := fits _ _ (need_hit check)
    rw [eval,found]
    exact ⟨x,rfl,ok⟩
  | field w name =>
    rw [infer] at check
    rw [eval]
    exact reads _ _ _ (need_hit check)
  | un op x ih =>
    rw [infer] at check
    obtain ⟨a,c,k⟩ := ok_bind check
    obtain ⟨u,hit,ok⟩ := ih fits c
    rw [eval,hit]
    exact unary_total ok (need_hit k)
  | bin op x y ix iy =>
    rw [infer] at check
    obtain ⟨a,c,k⟩ := ok_bind check
    obtain ⟨b,d,k⟩ := ok_bind k
    obtain ⟨u,hu,ok⟩ := ix fits c
    obtain ⟨v,hv,more⟩ := iy fits d
    rw [eval,hu,hv]
    exact binary_total ok more (need_hit k)
  | cond test x y it ix iy =>
    rw [infer] at check
    obtain ⟨a,c,k1⟩ := ok_bind check
    obtain ⟨b,d,k2⟩ := ok_bind k1
    obtain ⟨e,f,k⟩ := ok_bind k2
    simp only [Bind.bind,Except.bind,MonadExceptOf.throw,Pure.pure,Except.pure] at k
    split at k <;> try contradiction
    rename_i ok
    simp at ok
    obtain ⟨rfl,rfl⟩ := ok
    cases k
    obtain ⟨u,h,g⟩ := it fits c
    obtain ⟨yes,rfl⟩ := typed_bit g
    rw [eval,h]
    cases yes
    · exact iy fits f
    · exact ix fits d
  | bind name x body ix ib =>
    rw [infer] at check
    obtain ⟨a,c,k⟩ := ok_bind check
    obtain ⟨v,h,g⟩ := ix fits c
    rw [eval,h]
    exact ib (extend fits name g) k
  | fold item acc xs z body ix iz ib =>
    rw [infer] at check
    obtain ⟨Tyx,c,k⟩ := ok_bind check
    split at k <;> try contradiction
    obtain ⟨a,d,k⟩ := ok_bind k
    obtain ⟨b,f,k⟩ := ok_bind k
    simp only [Bind.bind,Except.bind,MonadExceptOf.throw,Pure.pure,Except.pure] at k
    split at k <;> try contradiction
    rename_i ok
    simp at ok
    cases ok.2
    cases k
    obtain ⟨u,h,g⟩ := ix fits c
    obtain ⟨vs,rfl,source⟩ := typed_many g
    obtain ⟨init,m,w⟩ := iz fits d
    rw [eval,h,m]
    simp only [Bind.bind,Except.bind]
    exact fold_returns source w (fun x y a b => ib (extend (extend fits acc a) item b) f)
  | call name x ix =>
    rw [infer] at check
    obtain ⟨⟨d,ds⟩,entry,k⟩ := ok_bind check
    obtain ⟨a,c,k⟩ := ok_bind k
    simp only [Bind.bind,Except.bind,MonadExceptOf.throw,Pure.pure,Except.pure] at k
    split at k <;> try contradiction
    rename_i ok
    simp at ok
    subst a
    cases k
    obtain ⟨u,h,g⟩ := ix fits c
    rw [eval,h,need_hit entry]
    exact calls name d ds (need_hit entry) u g

theorem library_total {schema pt lib s} (reads : Readable schema pt s)
    (closed : Closed schema pt lib) : Calls lib s := by
  induction closed with
  | nil => intro k d ds h; contradiction
  | @add lib d c verified ih =>
    intro k f tail hit
    rw [locate] at hit
    split at hit
    · cases hit
      intro v typed
      exact infer_total reads ih (extend (vacuous []) d.arg typed) verified.typed
    · exact ih _ _ _ hit

theorem eval_total {schema pt lib env types path e t s}
    (reads : Readable schema pt s) (closed : Closed schema pt lib) (fits : Fits env types)
    (check : infer schema pt lib types path e = .ok t) : Returns (eval lib s env e) t :=
  infer_total reads (library_total reads closed) fits check

end Rule.Space.Safety
