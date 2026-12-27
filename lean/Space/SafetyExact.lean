import Space.SafetyProgress
namespace Rule.Space.Safety
open Machine Cost Control

private theorem leave_necessary {p s n env tail out pc}
    (run : Machine.transfer p.library (restrict p.schema n.point (snapshot s)) env tail out = .ok pc) :
    CanLeave p s n env tail out := by
  cases out with
  | push => trivial
  | pop => intro h; subst tail; contradiction
  | ret =>
    rw [Machine.transfer] at run
    obtain ⟨_,_,run⟩ := ok_bind run
    obtain ⟨_,_,run⟩ := ok_bind run
    cases tail with
    | nil => contradiction
    | cons w ws =>
      cases w <;> try contradiction
      exact ⟨_,_,_,rfl⟩
  | endGame =>
    intro empty
    rw [Machine.transfer,empty] at run
    contradiction

private theorem unique_singleton {α : Type} {xs : List α} {k a}
    (e : Machine.unique k xs = .ok a) : xs = [a] := by
  match xs with
  | [] | _::_::_ => contradiction
  | [_] => cases e; rfl

private theorem exit_necessary {p s n layout l u extra} (checked : Checked p n.node layout)
    (full : Complete p.schema (snapshot s)) (bound : bindValues n.binding l.values = .ok extra)
    (fit : Fits (extra ++ n.env) layout) (e : execute p s n l = .ok u) :
    ExitReady p s n.node (extra ++ n.env) n.tail := by
  unfold execute at e
  rw [bound] at e
  obtain ⟨v,h,e⟩ := ok_bind e
  cases h
  obtain ⟨⟨_,_⟩,_,e⟩ := ok_bind e
  obtain ⟨_,chosen,e⟩ := ok_bind e
  obtain ⟨⟨g,out⟩,one,e⟩ := ok_bind e
  obtain ⟨_,landed,_⟩ := ok_bind e
  refine ⟨g,out,?_,leave_necessary landed⟩
  have filtered := exit_matches checked full fit
  exact (Except.ok.inj (filtered.symm.trans chosen)).trans (unique_singleton one)

theorem resolve_necessary {p s f tail n} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s))
    (e : resolve p s f tail = .ok n) :
    guards p s f = [n.node] ∧ n.env = f.env ∧ n.tail = tail ∧ n.mode ≠ .pick [] ∧
      bindOffer p.library (restrict p.schema n.node.point (snapshot s)) f.env n.node.offer =
        .ok (n.mode,n.dom,n.binding) := by
  unfold resolve at e
  obtain ⟨_,selected,e⟩ := ok_bind e
  obtain ⟨node,only,e⟩ := ok_bind e
  obtain ⟨_,_,e⟩ := ok_bind e
  obtain ⟨_,_,e⟩ := ok_bind e
  obtain ⟨⟨_,_,_⟩,offer,e⟩ := ok_bind e
  simp only [Bind.bind,Except.bind,MonadExceptOf.throw,Pure.pure,Except.pure] at e
  split at e <;> try contradiction
  rename_i nonempty
  split at e <;> try contradiction
  cases e
  exact ⟨(Except.ok.inj ((guard_matches verified full f).symm.trans selected)).trans
    (unique_singleton only),rfl,rfl,fun h => nonempty (beq_iff_eq.mpr h),offer⟩

theorem ready_of_progress {p s} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (progress : Progress p s) : Ready p s := by
  obtain ⟨ls,en,notEmpty,all⟩ := progress
  obtain ⟨label,rest,eq⟩ := List.ne_nil_iff_exists_cons.mp notEmpty
  obtain ⟨_,edge⟩ := (all label).mp (by simp [eq])
  obtain ⟨n,norm,_,_⟩ := edge_iff.mp edge
  obtain ⟨f,pc,member,_,_,_⟩ := normalized_offer norm
  have resolved : resolve p s f n.tail = .ok n := by
    cases h : resolve p s f n.tail <;> simp [normalize,pc,h,Except.map] at norm
    exact congrArg Except.ok norm
  obtain ⟨hit,env,_,mode,offered⟩ := resolve_necessary verified full resolved
  refine ⟨f,n.tail,n.node,pc,hit,?_⟩
  intro offer value
  rw [offered] at value
  cases value
  have labels : n.labels = ls := by simpa [enabled,norm,Except.map] using en
  refine ⟨mode,?_,?_⟩
  · change 0 < n.dom.card
    have same : n.labels.length = n.dom.card := by simp [Normal.labels,Domain.card_eq]
    rw [← same,labels,eq]
    simp
  · intro row mem extra bind
    obtain ⟨layout,checked⟩ := verify_checked verified member
    obtain ⟨_,_,_,o,adm⟩ := offer_total checked full f.env
    rw [offered] at o
    cases o
    obtain ⟨data,ok,fit⟩ := adm row mem
    change extra ∈ (bindValues n.binding row).toOption at bind
    rw [ok] at bind
    cases bind
    have legal : (⟨n.mode,row⟩ : Label) ∈ ls := by
      rw [← labels]
      exact List.mem_map.mpr ⟨row,mem,rfl⟩
    obtain ⟨u,stepOk⟩ := (all _).mp legal
    obtain ⟨m,h,_,exec⟩ := edge_iff.mp stepOk
    rw [norm] at h
    cases h
    rw [← env]
    exact exit_necessary checked full ok (fit _) exec

/-- 动态义务既足够也必要。保留每个域成员，不从成功执行子集反推输入域。 -/
theorem progress_iff {p s} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) : Progress p s ↔ Ready p s :=
  ⟨ready_of_progress verified full,step_progress verified full⟩

theorem reachable_iff {p initial s} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot initial)) (reach : Reach p initial s) :
    Progress p s ↔ Ready p s := progress_iff verified (reach_complete full reach)

theorem exact_event {p s l u} (edge : step p s l = .ok u) :
    ∃ ms, u.log = s.log ++ [⟨l,ms,u.now,u.pc⟩] ∧
      (∀ seat, observe u seat u.log.length =
        some (s.log.flatMap (fun e => project seat e.messages) ++ project seat ms)) ∧
      ∀ t alt, step p s l = .ok t → t.log = s.log ++ [⟨l,alt,t.now,t.pc⟩] →
        t = u ∧ alt = ms := by
  obtain ⟨_,_,_,exec⟩ := edge_iff.mp edge
  obtain ⟨_,ms,_,log⟩ := executed_event exec
  refine ⟨ms,log,?_,?_⟩
  · intro seat
    simp only [observe,Nat.le_refl,if_true,List.take_length]
    rw [log]
    simp
  · intro t alt other h
    have same := (deterministic other edge).1
    subst t
    exact ⟨rfl,by simpa using h.symm.trans log⟩

end Rule.Space.Safety
