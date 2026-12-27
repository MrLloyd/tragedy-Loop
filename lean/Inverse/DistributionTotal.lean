import Inverse.Distribution
import Inverse.Paging

/-! 直接页的生成成功与无下标描述。此层不涉及制作合法性或重放。 -/
namespace Inverse.Opening
open Lean

private theorem origin_total {places : Positions} {roles : List (String × Json)}
    (h : roles.map Prod.fst ⊆ places.map Prod.fst) :
    ∃ xs, roles.mapM (attachOrigin places) = some xs := by
  induction roles with
  | nil => exact ⟨[],rfl⟩
  | cons entry rest ih =>
    obtain ⟨area,ha⟩ := CastingPlan.lookup_exists (h (List.mem_map_of_mem List.mem_cons_self))
    obtain ⟨xs,hxs⟩ := ih (fun _ hx => h (List.mem_cons_of_mem entry.1 hx))
    rw [List.mapM_cons,hxs,attachOrigin,ha]
    exact ⟨_,rfl⟩

private theorem territory_length {b : Board} {r : Roster} (hr : r ∈ rosters b)
    (hm : (r.places.map Prod.fst).contains "大人物" = true) :
    r.territory = boards.length := by
  simp only [rosters,List.mem_flatMap,List.mem_map] at hr
  obtain ⟨g,_,t,_,rfl⟩ := hr
  exact if_pos hm

theorem assemble_total {b : Board} {r : Roster} {dist : CastingPlan.Distribution}
    {t : Nat} (cal : List Json) (l d : Nat) (hr : r ∈ rosters b)
    (hn : dist.roles.map Prod.fst = r.places.map Prod.fst) (ht : t < r.territory) :
    ∃ c, assemble b r cal l d t dist = some c := by
  obtain ⟨xs,hxs⟩ := origin_total (places := r.places) (roles := dist.roles)
    (by rw [hn]; exact fun _ h => h)
  by_cases hm : (r.places.map Prod.fst).contains "大人物" = true
  · rw [territory_length hr hm] at ht
    have ha := List.getElem?_eq_getElem ht
    cases hg : (r.places.map Prod.fst).contains "神灵" <;>
      cases hs : (r.places.map Prod.fst).contains "转校生" <;>
      cases hl : (r.places.map Prod.fst).contains "仙人" <;>
      simp only [assemble,hg,hs,hl,hm,ha,hxs,if_true,if_false,Bool.false_eq_true] <;>
      exact ⟨_,rfl⟩
  · cases hg : (r.places.map Prod.fst).contains "神灵" <;>
      cases hs : (r.places.map Prod.fst).contains "转校生" <;>
      cases hl : (r.places.map Prod.fst).contains "仙人" <;>
      simp only [assemble,hg,hs,hl,hm,hxs,if_true,if_false,Bool.false_eq_true] <;>
      exact ⟨_,rfl⟩

/-- 不需要任何配置解析或重放成功的假设，所有块内下标都产出待核验的 JSON。 -/
theorem configuration_total {b : Board} {bs : List Block} {k : Block} {i : Nat}
    (hb : blocks b = .ok bs) (hk : k ∈ bs) (nd : (k.roster.places.map Prod.fst).Nodup)
    (hi : i < k.size) : ∃ c, configuration b k i = some c := by
  have hr : k.roster ∈ rosters b := by
    cases hp : CastingPlan.plans b.m with
    | error => simp [blocks,hp,Bind.bind,Except.bind] at hb
    | ok ps => exact ((blocks_iff hb hp).mp hk).1
  obtain ⟨hc,hf⟩ := block_factors hb hk
  rw [hf] at hi
  simp only [Nat.mul_assoc,radix_bound] at hi
  obtain ⟨ha,_,_,ht,hp⟩ := hi
  obtain ⟨cal,hcal⟩ := calendar_total (Nat.lt_of_lt_of_eq ha hc)
  obtain ⟨dist,hd,hn⟩ := CastingPlan.get_total nd hp
  simp only [configuration,hcal,hd,Bind.bind,Option.bind]
  exact assemble_total _ _ _ hr hn ht

/-- 只要名单无重名，正页长的所有整页都能构造。 -/
theorem pages_ready {b : Board} {bs : List Block} {n : Nat}
    (hb : blocks b = .ok bs)
    (nd : ∀ r ∈ rosters b, (r.places.map Prod.fst).Nodup) (hn : 0 < n) :
    ∀ i, ∃ p, page b (i*n) n = .ok p := by
  apply (pages_success_iff hb hn).mpr
  intro k hk i hi
  cases hp : CastingPlan.plans b.m with
  | error => simp [blocks,hp,Bind.bind,Except.bind] at hb
  | ok ps => exact configuration_total hb hk (nd _ ((blocks_iff hb hp).mp hk).1) hi

/-- 组装可由逐日选项、轮日和领地坐标、排列与复制覆盖选择完全描述。 -/
theorem constructed_iff {b : Board} {r : Roster} {p : CastingPlan.Plan} {c : Json}
    (nd : (r.places.map Prod.fst).Nodup) :
    Constructed b r p c ↔
      ∃ cal, Picks r.calendar cal ∧
      ∃ l < r.loops, ∃ d < r.days, ∃ t < r.territory,
      ∃ dist, CastingPlan.Selects (r.places.map Prod.fst) p dist ∧
        assemble b r cal l d t dist = some c := by
  constructor
  · rintro ⟨cal,hc,l,hl,d,hd,t,ht,j,hj,dist,hg,ha⟩
    exact ⟨cal,hc,l,hl,d,hd,t,ht,dist,(CastingPlan.get_iff nd).mp ⟨j,hj,hg⟩,ha⟩
  · rintro ⟨cal,hc,l,hl,d,hd,t,ht,dist,hg,ha⟩
    obtain ⟨j,hj,he⟩ := (CastingPlan.get_iff nd).mpr hg
    exact ⟨cal,hc,l,hl,d,hd,t,ht,j,hj,dist,he,ha⟩

end Inverse.Opening
