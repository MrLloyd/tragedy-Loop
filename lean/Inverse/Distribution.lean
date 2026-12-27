import Inverse.DistributionVariants
import Inverse.Unrank
import Inverse.PagingRadix

/-! 对应 docs/inverse/shared-checks.md 的身份分配与下标互逆。 -/
namespace Inverse.CastingPlan
open Inverse.Opening

/-- 直接选择所有可行的普通排列、局外人身份、复制与覆盖目标。 -/
def Selects (names : List String) (p : Plan) (dist : Distribution) : Prop :=
  p.slots.length ≤ (ordinary names).length ∧
  ∃ ss, ss.Perm (padded names p) ∧
  ∃ outside ∈ outsiders names p,
  ∃ choice ∈ variants names p (freeCards ((ordinary names).zip ss)),
    distribute names p ((ordinary names).zip ss) outside choice = some dist

private def coordinates (names : List String) (p : Plan) (dist : Distribution)
    (a o v : Nat) : Prop :=
  ∃ ss, unrank (ordinary names).length (padded names p) (permutations (padded names p)) a = some ss ∧
  ∃ outside, (outsiders names p)[o]? = some outside ∧
  ∃ choice, (variants names p (freeCards ((ordinary names).zip ss)))[v]? = some choice ∧
    distribute names p ((ordinary names).zip ss) outside choice = some dist

private theorem get_at {names : List String} {p : Plan} {dist : Distribution} {i : Nat}
    (hl : p.slots.length ≤ (ordinary names).length) (hi : i < size names p) :
    let o := (outsiders names p).length
    let v := variantCount names p ((padded names p).count civilian)
    get? names p i = some dist ↔ coordinates names p dist (i/v/o) (i/v%o) (i%v) := by
  simp only [size,if_neg (Nat.not_lt.mpr hl)] at hi
  simp only [get?,guard,hl,hi,if_true,Bind.bind,Pure.pure,Option.bind_eq_some,coordinates]
  simp

private theorem index_iff (a o v : Nat) (Q : Nat → Nat → Nat → Prop) :
    (∃ i < a*o*v, Q (i/v/o) (i/v%o) (i%v)) ↔
      ∃ k < v, ∃ j < o, ∃ u < a, Q u j k := by
  rw [Nat.mul_comm (a*o) v, Nat.mul_comm a o,
    radix_exists v (o*a) (fun k m => Q (m/o) (m%o) k)]
  exact exists_congr fun k => and_congr_right fun _ => radix_exists o a (fun j u => Q u j k)

/-- 原排列反排、局外人列表、复制与覆盖列表对应的三位混合进制。 -/
theorem get_iff {names : List String} {p : Plan} {dist : Distribution}
    (nd : names.Nodup) :
    (∃ i < size names p, get? names p i = some dist) ↔ Selects names p dist := by
  by_cases hl : p.slots.length ≤ (ordinary names).length
  · have len := padded_length hl
    let o := (outsiders names p).length
    let v := variantCount names p ((padded names p).count civilian)
    have he : (∃ i < size names p, get? names p i = some dist) ↔
        ∃ i < size names p, coordinates names p dist (i/v/o) (i/v%o) (i%v) :=
      exists_congr fun _ => and_congr_right fun hi => get_at hl hi
    rw [he]
    simp only [size,if_neg (Nat.not_lt.mpr hl)]
    rw [index_iff _ o v (coordinates names p dist)]
    constructor
    · rintro ⟨k,_,j,_,u,_,ss,hs,outside,ho,choice,hv,hd⟩
      exact ⟨hl,ss,(unrank_perm len).mp ⟨u,hs⟩,outside,List.mem_iff_getElem?.mpr ⟨j,ho⟩,
        choice,List.mem_iff_getElem?.mpr ⟨k,hv⟩,hd⟩
    · rintro ⟨_,ss,hss,outside,ho,choice,hv,hd⟩
      obtain ⟨u,hu⟩ := (unrank_perm len).mpr hss
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp ho
      obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hv
      have hu' := (unrank_success len u).mp (by rw [hu]; rfl)
      obtain ⟨hj',_⟩ := List.getElem?_eq_some_iff.mp hj
      obtain ⟨hk',_⟩ := List.getElem?_eq_some_iff.mp hk
      rw [assigned_count nd hl hss] at hk'
      exact ⟨k,hk',j,hj',u,hu',ss,hu,outside,hj,choice,hk,hd⟩
  · simp [size,Nat.lt_of_not_ge hl,Selects,hl]

theorem lookup_exists {α : Type} {table : List (String × α)} {name : String}
    (h : name ∈ table.map Prod.fst) : ∃ s, table.lookup name = some s := by
  rw [← Option.ne_none_iff_exists']
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  intro hn
  have h' := List.lookup_eq_none_iff.mp hn x hx
  simp at h'

private theorem outside_some {names : List String} {p : Plan} {outside : Option String}
    (ho : outside ∈ outsiders names p) (hm : "局外人" ∈ names) : ∃ x, outside = some x := by
  simp only [outsiders,List.contains_iff_mem.mpr hm,if_true] at ho
  have hh : outside ∈ p.outside.map some := by
    split at ho
    · exact ho
    · exact (List.mem_filter.mp ho).1
  obtain ⟨x,_,hx⟩ := List.mem_map.mp hh
  exact ⟨x,hx.symm⟩

private theorem map_names {α : Type} {names : List String} {f : String → Option (String × α)}
    (h : ∀ x ∈ names, ∃ y, f x = some y ∧ y.1 = x) :
    ∃ ys, names.mapM f = some ys ∧ ys.map Prod.fst = names := by
  induction names with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy,hx⟩ := h x List.mem_cons_self
    obtain ⟨ys,hys,he⟩ := ih (fun z hz => h z (List.mem_cons_of_mem x hz))
    exact ⟨y :: ys,by simp [hy,hys],by simp [hx,he]⟩

/-- 有效排列给每张普通卡一个身份。模仿犯与局外人走各自分支，不访问普通表。 -/
theorem distribute_total {names : List String} {p : Plan} {ss : List Slot}
    {outside : Option String} (choice : Option String × Option String)
    (len : ss.length = (ordinary names).length) (ho : outside ∈ outsiders names p) :
    ∃ dist, distribute names p ((ordinary names).zip ss) outside choice = some dist ∧
      dist.roles.map Prod.fst = names := by
  let table := (ordinary names).zip ss
  have ok : ∀ name ∈ names, ∃ y, assignCard table outside name = some y ∧ y.1 = name := by
    intro x hx
    by_cases hm : x = "模仿犯"
    · subst x
      exact ⟨card "模仿犯" none,rfl,rfl⟩
    by_cases he : x = "局外人"
    · subst x
      obtain ⟨z,rfl⟩ := outside_some ho hx
      exact ⟨card "局外人" (some ⟨z,none,[]⟩),rfl,rfl⟩
    have m : x ∈ table.map Prod.fst := by
      rw [List.map_fst_zip (Nat.le_of_eq len.symm)]
      simp [ordinary,hx,hm,he]
    obtain ⟨s,hs⟩ := lookup_exists m
    exact ⟨card x (some s),by simp [assignCard,hm,he,hs],rfl⟩
  obtain ⟨ys,hys,he⟩ := map_names ok
  unfold table at hys
  unfold distribute
  rw [hys]
  exact ⟨_,rfl,he⟩

/-- 在界内的下标必有完整分配，卡名与输入顺序逐项相同。 -/
theorem get_total {names : List String} {p : Plan} {i : Nat}
    (nd : names.Nodup) (hi : i < size names p) :
    ∃ dist, get? names p i = some dist ∧ dist.roles.map Prod.fst = names := by
  have hl : p.slots.length ≤ (ordinary names).length := by
    by_cases hn : p.slots.length ≤ (ordinary names).length
    · exact hn
    · simp [size,Nat.lt_of_not_ge hn] at hi
  let v := variantCount names p ((padded names p).count civilian)
  let o := (outsiders names p).length
  have bounds : i < v * (o * permutations (padded names p)) := by
    rw [Nat.mul_comm v,Nat.mul_comm o]
    simpa only [size,if_neg (Nat.not_lt.mpr hl)] using hi
  rw [radix_bound,radix_bound] at bounds
  obtain ⟨hv,ho,ha⟩ := bounds
  have len := padded_length hl
  obtain ⟨ss,hs⟩ := Option.isSome_iff_exists.mp ((unrank_success len _).mpr ha)
  have hss := (unrank_perm len).mp ⟨_,hs⟩
  have ho' := List.getElem?_eq_getElem (l := outsiders names p) ho
  have he := assigned_count nd hl hss
  have hbound := Nat.lt_of_lt_of_eq hv he.symm
  have hv' := List.getElem?_eq_getElem hbound
  obtain ⟨dist,hd,hn⟩ := distribute_total (variants names p
      (freeCards ((ordinary names).zip ss)))[i%v] (hss.length_eq.trans len)
    (List.mem_of_getElem? ho' : _ ∈ outsiders names p)
  exact ⟨dist,(get_at hl hi).mpr ⟨ss,hs,_,ho',_,hv',hd⟩,hn⟩

/-- 按角色限制直接描述选择，与复制与覆盖列表的生成顺序无关。 -/
theorem selects_iff {names : List String} {p : Plan} {dist : Distribution}
    (nd : names.Nodup) :
    Selects names p dist ↔
    p.slots.length ≤ (ordinary names).length ∧
    ∃ ss, ss.Perm (padded names p) ∧
    ∃ outside, OutsideChoice names p outside ∧
    ∃ copy cover, CopyChoice names copy ∧
      CoverChoice p (freeCards ((ordinary names).zip ss)) copy cover ∧
      distribute names p ((ordinary names).zip ss) outside (copy,cover) = some dist := by
  constructor
  · rintro ⟨hl,ss,hs,outside,ho,⟨copy,cover⟩,hv,hd⟩
    obtain ⟨hcopy,hcover⟩ := (variants_iff nd).mp hv
    exact ⟨hl,ss,hs,outside,outsiders_iff.mp ho,copy,cover,hcopy,hcover,hd⟩
  · rintro ⟨hl,ss,hs,outside,ho,copy,cover,hcopy,hcover,hd⟩
    exact ⟨hl,ss,hs,outside,outsiders_iff.mpr ho,(copy,cover),
      (variants_iff nd).mpr ⟨hcopy,hcover⟩,hd⟩

/-- 给定任意允许的组合，身份表组装和实际下标访问同时成功。 -/
theorem combination_index {names : List String} {p : Plan} {ss : List Slot}
    {outside copy cover : Option String} (nd : names.Nodup)
    (hl : p.slots.length ≤ (ordinary names).length) (hs : ss.Perm (padded names p))
    (ho : OutsideChoice names p outside) (hcopy : CopyChoice names copy)
    (hcover : CoverChoice p (freeCards ((ordinary names).zip ss)) copy cover) :
    ∃ i < size names p, ∃ dist, get? names p i = some dist ∧
      distribute names p ((ordinary names).zip ss) outside (copy,cover) = some dist ∧
      dist.roles.map Prod.fst = names := by
  obtain ⟨dist,hd,hn⟩ := distribute_total (copy,cover)
    (hs.length_eq.trans (padded_length hl)) (outsiders_iff.mpr ho)
  have chosen : Selects names p dist :=
    (selects_iff nd).mpr ⟨hl,ss,hs,outside,ho,copy,cover,hcopy,hcover,hd⟩
  obtain ⟨i,hi,he⟩ := (get_iff nd).mpr chosen
  exact ⟨i,hi,dist,he,hd,hn⟩

end Inverse.CastingPlan
