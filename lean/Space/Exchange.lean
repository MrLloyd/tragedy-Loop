import Space.Submission
namespace Rule.Space

variable {κ υ : Type} [DecidableEq κ] [DecidableEq υ]

theorem permutation_write {rs qs : Bag κ υ} (h : rs.Perm qs) :
    write rs = write qs := by
  have eq (p : Req κ υ → Bool) : rs.any p = qs.any p := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,h.mem_iff]
  funext c
  simp only [write,eq]

theorem permutation_result (b : Pool κ υ) {rs qs : Bag κ υ} (h : rs.Perm qs) :
    result b rs = result b qs := by
  simp only [result,computed,permutation_balance b h,permutation_write h]

omit [DecidableEq υ] in
theorem permutation_supply (b : Pool κ υ) {rs qs : Bag κ υ} (h : rs.Perm qs) :
    Supply b rs ↔ Supply b qs := by
  simp only [Supply,enough,targets,stock,computed,permutation_balance b h,permutation_mass h]

theorem permutation_ready (used : List Nat) (b : Pool κ υ) {f g : Frozen κ υ}
    (t : f.stamp = g.stamp) (pre : f.before = g.before)
    (sources : f.origins.Perm g.origins) (h : f.requests.Perm g.requests)
    (valid : Ready used b f) : Ready used b g := by
  refine ⟨t ▸ valid.fresh,pre.symm.trans valid.frozen,valid.valid,
    sources.nodup_iff.mp valid.distinct,?_,?_,(permutation_supply b h).mp valid.supply⟩
  · intro r hr
    exact (valid.bound r (h.mem_iff.mpr hr)).imp_left sources.mem_iff.mp
  · intro r hr s hs
    exact valid.single r (h.mem_iff.mpr hr) s (h.mem_iff.mpr hs)

theorem submit_perm (used : List Nat) (b : Pool κ υ) {f g : Frozen κ υ}
    (next : Pool κ υ) (t : f.stamp = g.stamp) (pre : f.before = g.before)
    (sources : f.origins.Perm g.origins) (h : f.requests.Perm g.requests) :
    submit allocation used b f = .ok next ↔ submit allocation used b g = .ok next := by
  rw [submit_iff,submit_iff,permutation_result b h]
  exact and_congr ⟨permutation_ready used b t pre sources h,
    permutation_ready used b t.symm pre.symm sources.symm h.symm⟩ Iff.rfl

/-- 置换发生在各来源发出之前。写入结果及是否存在这条成功边均不变。 -/
theorem origin_perm (used : List Nat) (b : Pool κ υ) (t : Nat) {ps qs : List (Part κ υ)}
    (h : ps.Perm qs) (next : Pool κ υ) :
    submit allocation used b (freeze b t ps) = .ok next ↔
    submit allocation used b (freeze b t qs) = .ok next := by
  apply submit_perm (f := freeze b t ps) (g := freeze b t qs) used b next rfl rfl (h.map Part.source)
  simp only [freeze,List.flatMap_def]
  exact (h.map Part.emit).flatten

/-- 成功提交的结果保留原有资源键、赋值键和所有容量约束。 -/
theorem result_schema (b : Pool κ υ) (rs : Bag κ υ) :
    (result b rs).cells.map Cell.key = b.cells.map Cell.key ∧
    (result b rs).slots.map Slot.key = b.slots.map Slot.key ∧
    (result b rs).limits = b.limits := by
  simp [result,computed,balance,write,Function.comp_def]

theorem groups_bounded (used : List Nat) (b : Pool κ υ) (f : Frozen κ υ) (next : Pool κ υ)
    (h : submit allocation used b f = .ok next) :
    ∀ g ∈ next.limits, total next.cells g ≤ g.cap := by
  obtain ⟨ready,rfl⟩ := (submit_iff _ _ _ _).mp h
  exact ready.supply.2

end Rule.Space
