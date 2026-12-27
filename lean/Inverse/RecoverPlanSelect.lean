import Inverse.RecoverPlanSpecial

/-! 把普通卡的证据和原复制目标送入分配反排。LL.R9 的密钥条件、
    局外人取值和 BTX+ 的复制后覆盖在独立前提中逐项列出。 -/
namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence
open CastingPlan

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

variable {r : Row} {cards : List V} {ns : List String} {m : String} {p : Plan}

theorem no_cover (valid : Valid r) (plan : FromRow r m p) (other : m ≠ "BTX+") :
    r.lookup "extra.t" = some (.null cardT) ∧
    ∀ free copy, CoverChoice p free copy none := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_,rfl⟩ := plan
  have off : eval paramLib (validView r) locals (moduleIs "BTX+") = .ok (.b false) := by
    simp [moduleIs,E.eq,E.key,eval.eq_5,eval.eq_1,field_now h.modKey,Binary.apply,
      Bind.bind,Except.bind,Pure.pure,Except.pure,other]
  obtain ⟨u,lookup,ty⟩ := legal_field (k := "extra.t") (t := .opt cardT) valid rfl
  have null : u = .null cardT := by
    rcases typed_opt ty with h | ⟨v,rfl,tag⟩
    · exact h
    obtain ⟨n,rfl⟩ := typed_key tag
    have need := required (k := "t") (e := both (moduleIs "BTX+") (no (empty commonCards)))
      (o := some n) (t := cardT) (f := V.key "卡") valid
      (List.mem_iff_getElem?.mpr ⟨8,rfl⟩) lookup
    have eq := (checked_both need).1
    rw [off] at eq
    cases eq
  subst u
  refine ⟨(visible_lookup (σ := Casting.schema) (pt := 0) (w := .now)
    (k := "extra.t") (t := .opt cardT) rfl r).symm.trans lookup,?_⟩
  intro free copy
  exact (if_pos (Or.inl other)).mpr rfl

/-- 每个普通身份来自同一原行，复制与覆盖参数也取自原行。 -/
def Selected (r : Row) (cards : List V) (ns : List String) (p : Plan)
    (outside : Option String) (dist : Distribution) : Prop :=
  ∃ ss copy cover, Allocated r cards ns p ss ∧
    r.lookup "extra.copy" = some (optV cardT (V.key "卡") copy) ∧
    r.lookup "extra.t" = some (optV cardT (V.key "卡") cover) ∧
    distribute ns p ((CastingPlan.ordinary ns).zip ss) outside (copy,cover) = some dist

theorem select_of_choices {outside : Option String}
    (valid : Valid r) (plan : FromRow r m p)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (order : (cards.map cardName).Perm ns) (ho : OutsideChoice ns p outside)
    (extra : ∀ ss copy, Allocated r cards ns p ss →
      r.lookup "extra.copy" = some (optV cardT (V.key "卡") copy) →
      ∃ cover, r.lookup "extra.t" = some (optV cardT (V.key "卡") cover) ∧
        CoverChoice p (freeCards ((CastingPlan.ordinary ns).zip ss)) copy cover) :
    ∃ dist, Selects ns p dist ∧ Selected r cards ns p outside dist := by
  obtain ⟨hl,ss,hs,assigned⟩ := ordinary_assignment valid plan read order
  obtain ⟨raw,ev,_,_⟩ := show Allocated r cards ns p ss from assigned
  obtain ⟨copy,hc,good⟩ := copied valid read order ev
  obtain ⟨cover,ht,ok⟩ := extra ss copy assigned hc
  have nd := legal_nodup valid read order
  obtain ⟨i,hi,dist,hidx,hd,_⟩ := combination_index nd hl hs ho good ok
  exact ⟨dist,(get_iff nd).mp ⟨i,hi,hidx⟩,ss,copy,cover,assigned,hc,ht,hd⟩

theorem select_without_cover {outside : Option String}
    (valid : Valid r) (plan : FromRow r m p)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (order : (cards.map cardName).Perm ns) (ho : OutsideChoice ns p outside)
    (other : m ≠ "BTX+") :
    ∃ dist, Selects ns p dist ∧ Selected r cards ns p outside dist := by
  obtain ⟨ht,h⟩ := no_cover valid plan other
  exact select_of_choices valid plan read order ho (fun _ _ _ _ => ⟨none,ht,h _ _⟩)

/-- 不含局外人、未选 LL.R9、且无需十周年覆盖时，原行直接产生合法分配。 -/
theorem select_plain (valid : Valid r) (plan : FromRow r m p)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (order : (cards.map cardName).Perm ns) (noOut : "局外人" ∉ ns)
    (noKey : "LL.R9" ∉ p.x) (other : m ≠ "BTX+") :
    ∃ dist, Selects ns p dist ∧ Selected r cards ns p none dist := by
  exact select_without_cover valid plan read order (by simp [OutsideChoice,noOut,noKey]) other

end Inverse.RecoverPlan
