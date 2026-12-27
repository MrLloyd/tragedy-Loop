import Space.SafetyOffer

namespace Rule.Space.Safety
open Machine Cost

def writesAt (p : Program) (n : Node) (s : Snapshot) (env : Row) (xs : List (String × E)) :=
  xs.mapM fun (k,x) => do return (k,← eval p.library (restrict p.schema n.point s) env x)

theorem writes_total {p n s env layout xs} (checked : Checked p n layout)
    (full : Complete p.schema s) (fit : Fits env layout) (safe : Writes p n layout xs) :
    ∃ patch, writesAt p n s env xs = .ok patch ∧ patch.map Prod.fst = xs.map Prod.fst ∧
      Installable p.schema n.point patch := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp [Installable]⟩
  | cons a xs ih =>
    obtain ⟨k,x⟩ := a
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp safe.1
    obtain ⟨t,permit,valid⟩ := safe.2 k x (by simp)
    obtain ⟨v,result,typed⟩ := checked_eval checked full fit valid
    obtain ⟨tail,more,keysEq,can⟩ := ih
      ⟨distinct,fun name y h => safe.2 name y (by simp [h])⟩
    refine ⟨(k,v)::tail,?_,by simp [keysEq],by simpa [keysEq] using safe.1,?_⟩
    · unfold writesAt at more ⊢
      rw [List.mapM_cons,more]
      simp only [result,Bind.bind,Except.bind,Pure.pure,Except.pure]
    · intro j u member
      rcases List.mem_cons.mp member with eq|hm
      · cases eq
        exact ⟨by rw [typed.1]; exact permit,typed.2⟩
      · exact can.2 _ _ hm

theorem patch_total {p s n layout env} (checked : Checked p n.node layout)
    (full : Complete p.schema (snapshot s)) (fit : Fits env layout) :
    ∃ raw u, executePatch p s n env = .ok (raw,u) ∧
      Typed raw outputT ∧ Complete p.schema u := by
  obtain ⟨pre,e,_,can⟩ := writes_total checked full fit checked.pre
  obtain ⟨mid,put1,hm⟩ := install_total full can
  obtain ⟨raw,r,t⟩ := checked_eval checked hm fit checked.raw
  obtain ⟨patch,f,_,can2⟩ := writes_total checked hm fit checked.patch
  obtain ⟨u,put2,h⟩ := install_total hm can2
  refine ⟨raw,u,?_,t,h⟩
  simp only [writesAt,Bind.bind,Except.bind,Pure.pure,Except.pure] at e f
  simp only [executePatch,e,put1,r,f,put2,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem publish_total {p n layout s raw} (checked : Checked p n layout)
    (full : Complete p.schema s) (ok : Typed raw outputT) :
    ∃ v ms, eval p.library (restrict p.schema n.point s) [("原消息",raw)] p.publish = .ok v ∧
      messages v = .ok ms := by
  obtain ⟨v,e,t⟩ := checked_eval checked full (extend (vacuous []) _ ok) checked.publish
  obtain ⟨ms,m⟩ := decode_messages t
  exact ⟨v,ms,e,m⟩

theorem install_complete {σ pt s xs u} (full : Complete σ s) (edge : install σ pt s xs = .ok u) :
    Complete σ u := by
  induction xs generalizing s with
  | nil => cases edge; exact full
  | cons a xs ih =>
    obtain ⟨k,v⟩ := a
    rw [install] at edge
    split at edge <;> try contradiction
    split at edge <;> try contradiction
    rename_i _ hv
    exact ih (put_complete full hv) edge

theorem patch_complete {p s n env r u} (full : Complete p.schema (snapshot s))
    (edge : executePatch p s n env = .ok (r,u)) : Complete p.schema u := by
  unfold executePatch at edge
  obtain ⟨_,_,h⟩ := ok_bind edge
  obtain ⟨_,a,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,b,h⟩ := ok_bind h
  cases h
  exact install_complete (install_complete full a) b

theorem step_complete {p s l t} (full : Complete p.schema (snapshot s))
    (edge : step p s l = .ok t) : Complete p.schema (snapshot t) := by
  obtain ⟨n,_,_,h⟩ := edge_iff.mp edge
  unfold execute at h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨⟨r,u⟩,ok,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨⟨_,_⟩,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  cases h
  have now := (patch_complete full ok).1
  refine ⟨now,now,?_⟩
  intro old mem
  simp only [record,snapshot,List.map_append,List.map_singleton,List.mem_append,
    List.mem_singleton] at mem
  exact mem.elim (full.2.2 old) (fun e => e.symm ▸ now)

/-- 实际可达行的字段覆盖与规范值性质。此方向连静态检查都不需要。 -/
theorem reach_complete {p s t} (initial : Complete p.schema (snapshot s))
    (reach : Reach p s t) : Complete p.schema (snapshot t) := by
  induction reach with
  | initial => exact initial
  | extend _ edge ih => exact step_complete ih edge

end Rule.Space.Safety
