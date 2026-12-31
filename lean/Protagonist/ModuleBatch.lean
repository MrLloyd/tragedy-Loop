import Protagonist.ModuleActor

/-! 预定域变宽时，医院及都市的保护表可能从不存在变为存在。
    对实际预定缺少 G10 绑定时，这些新行只读到有效角色槽。
    同一批的死时来源与 317 清筹仍复用原槽及原日期。 -/
namespace Joint.ModuleSupport
open Support

variable {p q : Scope} {ρ σ : Value} {e : Section} {r : Read}

private theorem bound_day {t : Item} {ts : List Item} {i : String}
    (has : readItem ts i = some t) (area : t.area?.isSome = true) :
    ts.any (·.area?.isSome) = true := by
  simp only [readItem,Bind.bind,Option.bind_eq_some] at has
  obtain ⟨_,_,hit⟩ := has
  exact List.any_eq_true.mpr ⟨_,List.mem_of_getElem? hit,area⟩

theorem Transfer.deaths (h : Transfer p q ρ σ) (day : DayRead p q ρ σ e.date e.code)
    (actual : ∀ a ∈ r.prior.living, p.options a ≠ [])
    (good : Holds ρ (deathRows p e (items p e.date e.code) r)) :
    Holds σ (deathRows q e (items q e.date e.code) r) := by
  simp only [deathRows,holds_append,holds_map] at good ⊢
  constructor
  · split
    · rw [holds_map]
      intro a live
      obtain ⟨x,_,next,first,after⟩ := h.pick a (actual _ live)
      apply (pair_allows _ _ _ _ _).mpr
      refine ⟨day.next,next,?_⟩
      unfold SlotAt at first after
      simp only [dayAxis,day.after,Option.any,after]
      cases area : day.t.area? with
      | none => simp only [areaRead,area]
      | some z =>
        have bound := bound_day day.before (by simp [area])
        have pairs := good.1
        rw [if_pos bound,holds_map] at pairs
        have yes := ((pair_allows _ _ _ _ _).mp (pairs _ live)).2.2
        simpa only [dayAxis,day.before,Option.any,first,h.toWider.current,areaRead,Scope.immune,
          h.mode] using yes
    · simp [Holds]
  · intro a mem
    apply Same.positive _ (good.2 a mem)
    apply h.role
    intro role
    simp only [Scope.immune,h.mode]

theorem Transfer.fools (h : Transfer p q ρ σ) (day : DayRead p q ρ σ e.date e.code)
    (good : Holds ρ (foolRows p e (items p e.date e.code))) :
    Holds σ (foolRows q e (items q e.date e.code)) := by
  simp only [foolRows,h.mode] at good ⊢
  by_cases other : (q.m != "MC") = true
  · simp [other,Holds]
  simp only [other,Bool.false_eq_true,↓reduceIte,holds_flatMap,holds_map,pair_allows,dayAxis,day.before,day.after,Option.any]
    at good ⊢
  intro r mem a was
  obtain ⟨_,hit,val⟩ := good r mem a was
  obtain ⟨x,_,valid,first,next⟩ := h.pick a (axis_present (p := p) (ρ := ρ) hit)
  unfold SlotAt at first next
  exact ⟨day.next,valid,by simpa only [first,next,h.toWider.current] using val⟩

def InBatch (e : Section) (r : Read) := r ∈ e.body ∧ (r.hasDeath || r.spent) = true

private theorem parallel_dead (h : Transfer p q ρ σ) (rs : List Read) :
    Parallel ρ σ
      (rs.flatMap fun r => (r.post.dead.filter (!r.prior.dead.contains ·)).map fun a =>
        p.atRole r.prior a (deathKey p r.prior))
      (rs.flatMap fun r => (r.post.dead.filter (!r.prior.dead.contains ·)).map fun a =>
        q.atRole r.prior a (deathKey q r.prior)) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    apply Parallel.append _ ih
    apply Parallel.mapped
    intro a _
    apply h.role
    intro role
    simp only [deathKey,h.plan]

theorem Transfer.events (h : Transfer p q ρ σ) (day : DayRead p q ρ σ e.date e.code)
    (actual : ∀ r, InBatch e r → ∀ a ∈ r.prior.living, p.options a ≠ [])
    (good : Holds ρ (eventRows p e)) : Holds σ (eventRows q e) := by
  simp only [eventRows,holds_append,holds_flatMap] at good ⊢
  refine ⟨⟨⟨h.actors day good.1.1.1,?_⟩,?_⟩,h.fools day good.2⟩
  · intro r mem
    exact h.deaths day (actual _ (List.mem_filter.mp mem)) (good.1.1.2 _ mem)
  · have same := parallel_dead h (e.body.filter fun r => r.hasDeath || r.spent)
    have old := good.1.2
    split at old
    · rename_i yes
      rw [if_pos yes]
      exact same.someRows_kept (h.sources _) old
    · rename_i no
      rw [if_neg no]
      split at old
      · rename_i yes
        rw [if_pos yes]
        exact same.deny old
      · rename_i no
        rw [if_neg no]
        simp [Holds]

theorem Transfer.fake (h : Transfer p q ρ σ) (c : Context)
    (day : DayRead p q ρ σ e.date e.code)
    (good : Holds ρ (fakeRows c p e)) : Holds σ (fakeRows c q e) := by
  simp only [fakeRows,h.mode,h.plan] at good ⊢
  split at good
  · rename_i skip;rw [if_pos skip];simp [Holds]
  · rename_i test
    simp only [test,Bool.false_eq_true,↓reduceIte,holds_one,allows_unary,dayAxis,day.before,day.after]
      at good ⊢
    exact ⟨day.next,good.2⟩

end Joint.ModuleSupport
