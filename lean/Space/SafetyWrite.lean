import Space.SafetyExact

namespace Rule.Space.Safety
open Machine Control Cost

theorem install_present {σ pt s patch u k value}
    (run : install σ pt s patch = .ok u) (member : (k,value) ∈ patch) :
    u.now.lookup k = some value := by
  induction patch generalizing s with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨name,v⟩ := a
    rw [install] at run
    split at run <;> try contradiction
    rename_i fresh
    split at run <;> try contradiction
    rename_i _ ok
    rcases List.mem_cons.mp member with same|tail
    · cases same
      exact ((install_frame run).2.2 _ (.inl fresh)).trans (put_scope ok).2.2.1
    · exact ih run tail

theorem written_eval {p n s env writes patch k x}
    (run : writesAt p n s env writes = .ok patch) (member : (k,x) ∈ writes) :
    ∃ v, eval p.library (restrict p.schema n.point s) env x = .ok v ∧ (k,v) ∈ patch := by
  unfold writesAt at run
  induction writes generalizing patch with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨name,y⟩ := a
    rw [List.mapM_cons] at run
    obtain ⟨row,one,h⟩ := ok_bind run
    obtain ⟨rows,tail,e⟩ := ok_bind h
    cases e
    obtain ⟨v,value,made⟩ := ok_bind one
    cases made
    rcases List.mem_cons.mp member with same|mem
    · cases same
      exact ⟨v,value,List.mem_cons_self ..⟩
    · obtain ⟨v,hit,here⟩ := ih tail mem
      exact ⟨v,hit,List.mem_cons_of_mem _ here⟩

theorem commit_lookup {p s n l u env k x}
    (run : execute p s n l = .ok u)
    (bound : bindValues n.binding l.values = .ok env)
    (written : (k,x) ∈ n.node.effect.patch) :
    ∃ before mid value, writesAt p n.node (snapshot s) (env ++ n.env) n.node.effect.pre =
        .ok before ∧ install p.schema n.node.point (snapshot s) before = .ok mid ∧
      eval p.library (restrict p.schema n.node.point mid) (env ++ n.env) x = .ok value ∧
      u.now.lookup k = some value := by
  unfold execute at run
  rw [bound] at run
  obtain ⟨_,e,run⟩ := ok_bind run
  cases e
  obtain ⟨⟨_,_⟩,patch,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  cases run
  unfold executePatch at patch
  obtain ⟨before,pre,r⟩ := ok_bind patch
  obtain ⟨mid,installed,r⟩ := ok_bind r
  obtain ⟨_,_,r⟩ := ok_bind r
  obtain ⟨_,writes,r⟩ := ok_bind r
  obtain ⟨_,committed,r⟩ := ok_bind r
  cases r
  obtain ⟨v,eval,mem⟩ := written_eval (p := p) (n := n.node) (s := mid)
    (env := env ++ n.env) writes written
  exact ⟨before,mid,v,pre,installed,eval,install_present committed mem⟩

theorem simple_lookup {p s n l u env k x}
    (run : execute p s n l = .ok u)
    (bound : bindValues n.binding l.values = .ok env)
    (single : n.node.effect.pre = [])
    (written : (k,x) ∈ n.node.effect.patch) :
    ∃ value, eval p.library (restrict p.schema n.node.point (snapshot s)) (env ++ n.env) x =
      .ok value ∧ u.now.lookup k = some value := by
  obtain ⟨_,_,v,pre,h,e,t⟩ := commit_lookup run bound written
  rw [single] at pre
  cases pre
  cases h
  exact ⟨v,e,t⟩

theorem normalized_at {p s f tail n} (pc : s.pc = .live (.run f) tail)
    (norm : normalize p s = .ok (some n)) : resolve p s f tail = .ok n := by
  cases e : resolve p s f tail <;> simp [normalize,pc,e,Except.map] at norm
  exact congrArg Except.ok norm

theorem active_step {p s f tail node l u} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s))
    (pc : s.pc = .live (.run f) tail)
    (active : guards p s f = [node]) (edge : step p s l = .ok u) :
    ∃ n, n.node = node ∧ n.env = f.env ∧ n.tail = tail ∧
      bindOffer p.library (restrict p.schema node.point (snapshot s)) f.env node.offer =
        .ok (n.mode,n.dom,n.binding) ∧
      l ∈ n.labels ∧ execute p s n l = .ok u := by
  obtain ⟨n,norm,member,run⟩ := edge_iff.mp edge
  obtain ⟨hit,env,stack,_,offered⟩ := resolve_necessary verified full (normalized_at pc norm)
  have same := (List.cons.inj (hit.symm.trans active)).1
  subst node
  exact ⟨n,rfl,env,stack,offered,member,run⟩

end Rule.Space.Safety

namespace Rule.Space.Safety
open Machine Control Cost

theorem writes_names {p n s env xs patch}
    (run : writesAt p n s env xs = .ok patch) : patch.map Prod.fst = xs.map Prod.fst := by
  unfold writesAt at run
  induction xs generalizing patch with
  | nil => cases run; rfl
  | cons x xs ih =>
    obtain ⟨k,name⟩ := x
    rw [List.mapM_cons] at run
    obtain ⟨_,e,r⟩ := ok_bind run
    obtain ⟨_,tail,h⟩ := ok_bind r
    cases h
    obtain ⟨_,_,e⟩ := ok_bind e
    cases e
    exact congrArg (List.cons k) (ih tail)

theorem untouched {p s n l u k} (run : execute p s n l = .ok u)
    (fixed : k ∉ (n.node.effect.pre ++ n.node.effect.patch).map Prod.fst) :
    u.now.lookup k = s.now.lookup k := by
  unfold execute at run
  obtain ⟨raw,_,run⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,patch,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  cases run
  unfold executePatch at patch
  obtain ⟨_,pre,patch⟩ := ok_bind patch
  obtain ⟨mid,one,patch⟩ := ok_bind patch
  obtain ⟨_,_,patch⟩ := ok_bind patch
  obtain ⟨_,post,patch⟩ := ok_bind patch
  obtain ⟨_,two,patch⟩ := ok_bind patch
  cases patch
  have a := writes_names (p := p) (s := snapshot s) (n := n.node) (env := raw ++ n.env) pre
  have b := writes_names (p := p) (s := mid) (n := n.node) (env := raw ++ n.env) post
  simp only [List.map_append,List.mem_append,not_or] at fixed
  exact ((install_frame two).2.2 k (.inl (by rw [b]; exact fixed.2))).trans
    ((install_frame one).2.2 k (.inl (by rw [a]; exact fixed.1)))

end Rule.Space.Safety
