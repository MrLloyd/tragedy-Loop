import Inverse.RecoverCoverCopy

/-! BTX+ 十周年单点覆盖从正式 F2.平民选取。名单中平民槽均保留，
    模仿犯复制到平民时也可独立被选中。 -/
namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence
open CastingPlan

set_option maxRecDepth 13000
set_option maxHeartbeats 1800000

variable {r : Row} {cards raw : List V} {ns : List String} {p : Plan} {m : String}


/-- 任意原行和对应的普通卡表，均可沿用原覆盖参数。 -/
theorem cover_plus (valid : Valid r) (plan : FromRow r m p)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (order : (cards.map cardName).Perm ns) (plus : p.m = "BTX+") :
    ∀ ss copy, Allocated r cards ns p ss →
    r.lookup "extra.copy" = some (optV cardT (V.key "卡") copy) →
    ∃ target, r.lookup "extra.t" = some (optV cardT (V.key "卡") target) ∧
      CoverChoice p (freeCards ((CastingPlan.ordinary ns).zip ss)) copy target := by
  intro ss copy alloc copyRead
  have free := free_iff valid plan read order alloc
  obtain ⟨raw,ev,_⟩ := alloc
  obtain ⟨target,xs,lookup,run,empty,has⟩ := plain_flags valid plan plus
  obtain ⟨rs,body,mem⟩ := plain_members run
  have entries := original_iff valid plan read order ev copyRead body
  let fs := freeCards ((CastingPlan.ordinary ns).zip ss)
  refine ⟨target,lookup,?_⟩
  cases target with
  | none =>
    have nil : fs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro n hn
      have there := (mem n).mpr ((entries n).1 ((free n).mp hn))
      rw [empty rfl] at there
      contradiction
    exact (if_pos (Or.inr nil)).mpr rfl
  | some n =>
    have covered : n ∈ fs ∨ (n = "模仿犯" ∧ ∃ y ∈ fs, copy = some y) := by
      rcases (entries n).2 ((mem n).mp (has n rfl)) with h|⟨e,y,hy,eq⟩
      · exact .inl ((free n).mpr h)
      · exact .inr ⟨e,y,(free y).mpr hy,eq⟩
    have nonempty : fs ≠ [] := by
      intro nil
      rw [nil] at covered
      simp at covered
    exact (if_neg (not_or.mpr ⟨fun h => h plus,nonempty⟩)).mpr ⟨n,covered,rfl⟩

end Inverse.RecoverPlan
