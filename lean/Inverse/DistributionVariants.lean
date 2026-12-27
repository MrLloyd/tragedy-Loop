import Inverse.CastingPlan

/-! 对应 docs/inverse/shared-checks.md 的复制目标与覆盖数量。 -/
namespace Inverse.CastingPlan

theorem padded_length {names : List String} {p : Plan}
    (hl : p.slots.length ≤ (ordinary names).length) :
    (padded names p).length = (ordinary names).length := by
  simp only [padded,List.length_append,List.length_replicate]
  omega

private theorem filter_sublist {xs ys : List String} (nd : xs.Nodup) (hs : ys.Sublist xs) :
    xs.filter ys.contains = ys := by
  induction hs with
  | slnil => rfl
  | @cons ys xs a h ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp nd
    have h' : a ∉ ys := fun hm => ha (h.subset hm)
    simp [List.filter_cons,h',ih hn]
  | @cons₂ ys xs a h ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp nd
    have eq : xs.filter (a :: ys).contains = xs.filter ys.contains := by
      apply List.filter_congr
      intro x hx
      have hne : x ≠ a := by rintro rfl; exact ha hx
      simp [List.contains_cons,hne,Ne.symm hne]
    rw [List.filter_cons,if_pos (List.contains_iff_mem.mpr List.mem_cons_self),eq,ih hn]

private theorem copy_count (xs free : List String) :
    ((xs.map some).flatMap fun target =>
      let candidates := if target.any free.contains then "模仿犯" :: free else free
      candidates.map fun t => (target,some t)).length =
    xs.length * free.length + (xs.filter free.contains).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.flatMap_cons,List.length_append,ih]
    cases h : free.contains x <;>
      simp only [List.map_cons,List.flatMap_cons,List.length_append,List.length_map,
        List.length_cons,List.filter_cons,Option.any,h,Bool.false_eq_true,if_false,if_true,
        Nat.add_mul,Nat.one_mul,ih] <;> omega

private theorem no_cover_count (xs : List (Option String)) :
    (xs.flatMap fun x => [(x,(none : Option String))]).length = xs.length := by
  induction xs <;> simp_all

/-- 普通平民列表按名单顺序抽取，故模仿犯可复制到其中的每个人恰好一次。 -/
theorem variants_length {names free : List String} (p : Plan)
    (nd : names.Nodup) (hs : free.Sublist (ordinary names)) :
    (variants names p free).length = variantCount names p free.length := by
  have hm : "模仿犯" ∉ ordinary names := by simp [ordinary]
  have sub : (ordinary names).Sublist (names.erase "模仿犯") := by
    have he : ordinary (names.erase "模仿犯") = ordinary names :=
      List.erase_filter.symm.trans (List.erase_of_not_mem hm)
    rw [← he]
    exact List.filter_sublist
  have hf := filter_sublist (nd.erase "模仿犯") (hs.trans sub)
  by_cases hmimic : "模仿犯" ∈ names
  · have he := List.length_erase_of_mem hmimic
    by_cases hb : p.m = "BTX+"
    · by_cases hnil : free = []
      · simp [variants,variantCount,hb,hnil,hmimic,no_cover_count,he,-List.length_flatMap]
      · have hlen := List.length_pos_iff.mpr hnil
        simp [variants,variantCount,hb,hnil,hlen,hmimic,copy_count,hf,he,-List.length_flatMap]
    · simp [variants,variantCount,hb,hmimic,no_cover_count,he,-List.length_flatMap]
  · by_cases hb : p.m = "BTX+"
    · by_cases hnil : free = []
      · simp [variants,variantCount,hb,hnil,hmimic]
      · have hlen := List.length_pos_iff.mpr hnil
        simp [variants,variantCount,hb,hnil,hlen,hmimic]
    · simp [variants,variantCount,hb,hmimic]

private theorem free_count {names : List String} {ss : List Slot} (eq : ss.length = names.length) :
    (freeCards (names.zip ss)).length = ss.count civilian := by
  induction ss generalizing names with
  | nil => simp [freeCards]
  | cons x xs ih =>
    cases names with
    | nil => simp at eq
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at eq
      have h := ih eq
      unfold freeCards at *
      cases hx : x == civilian <;>
        simp only [List.zip_cons_cons,List.filter_cons,List.count_cons,hx,if_true,
          Bool.false_eq_true,if_false,List.map_cons,List.length_cons,h,Nat.add_zero]

/-- 正式槽自带来源，不含空来源平民时，实际计数恰是旧公式的补足数。 -/
theorem padded_count_eq {names : List String} {p : Plan} (hc : civilian ∉ p.slots) :
    (padded names p).count civilian = (ordinary names).length - p.slots.length := by
  rw [padded,List.count_append,List.count_eq_zero.mpr hc,List.count_replicate]
  simp

theorem variant_count_eq {names : List String} {p : Plan} (hc : civilian ∉ p.slots) :
    variantCount names p ((padded names p).count civilian) =
      variantCount names p ((ordinary names).length - p.slots.length) := by
  rw [padded_count_eq hc]

/-- 由实际普通槽排列得到的覆盖表与混合进制的基数一致。 -/
theorem assigned_count {names : List String} {p : Plan} {ss : List Slot}
    (nd : names.Nodup)
    (hl : p.slots.length ≤ (ordinary names).length) (ha : ss.Perm (padded names p)) :
    (variants names p (freeCards ((ordinary names).zip ss))).length =
      variantCount names p ((padded names p).count civilian) := by
  have len := ha.length_eq.trans (padded_length hl)
  have hs : (freeCards ((ordinary names).zip ss)).Sublist (ordinary names) := by
    have sub : (freeCards ((ordinary names).zip ss)).Sublist
        (((ordinary names).zip ss).map Prod.fst) := List.filter_sublist.map _
    rw [List.map_fst_zip (Nat.le_of_eq len.symm)] at sub
    exact sub
  rw [variants_length p nd hs,free_count len,ha.count_eq]

/-- 局外人身份选自外部目录。LL.R9 的密钥可以来自普通单面槽或局外人。 -/
def OutsideChoice (names : List String) (p : Plan) (outside : Option String) : Prop :=
  (if "局外人" ∈ names then ∃ role ∈ p.outside, some role = outside else outside = none) ∧
  ("LL.R9" ∈ p.x →
    (((∃ s ∈ p.slots, s.front = "密钥" ∧ s.back = none) ∨ outside = some "密钥") ↔
      p.added = none))

theorem outsiders_iff {names : List String} {p : Plan} {outside : Option String} :
    outside ∈ outsiders names p ↔ OutsideChoice names p outside := by
  let opts := if names.contains "局外人" then p.outside.map some else [none]
  have member : outside ∈ opts ↔
      (if "局外人" ∈ names then ∃ role ∈ p.outside, some role = outside else outside = none) := by
    by_cases hx : "局外人" ∈ names <;> simp [opts,hx]
  let key := p.slots.any fun s => s.front == "密钥" && s.back.isNone
  have needed : ((key || outside == some "密钥") == p.added.isNone) = true ↔
      (((∃ s ∈ p.slots, s.front = "密钥" ∧ s.back = none) ∨ outside = some "密钥") ↔
        p.added = none) := by
    rw [beq_iff_eq,Bool.eq_iff_iff]
    simp [key]
  unfold OutsideChoice
  rw [← member,← needed]
  by_cases h : "LL.R9" ∈ p.x <;> simp [outsiders,h,opts,key]

def CopyChoice (names : List String) (copy : Option String) : Prop :=
  if "模仿犯" ∈ names then ∃ x ∈ names, x ≠ "模仿犯" ∧ some x = copy else copy = none

def CoverChoice (p : Plan) (free : List String) (copy cover : Option String) : Prop :=
  if p.m ≠ "BTX+" ∨ free = [] then cover = none else
    ∃ x, (x ∈ free ∨ (x = "模仿犯" ∧ ∃ y ∈ free, copy = some y)) ∧ some x = cover

private theorem targets_iff {x : String} {free : List String} {copy : Option String} :
    x ∈ (if copy.any free.contains then "模仿犯" :: free else free) ↔
      x ∈ free ∨ (x = "模仿犯" ∧ ∃ y ∈ free, copy = some y) := by
  cases copy with
  | none => simp
  | some y =>
    by_cases h : y ∈ free <;> simp [h,or_comm]

/-- 覆盖目标恰好是普通平民，另加成功复制普通平民时的模仿犯本人。 -/
theorem variants_iff {names free : List String} {p : Plan} {copy cover : Option String}
    (nd : names.Nodup) :
    (copy,cover) ∈ variants names p free ↔
      CopyChoice names copy ∧ CoverChoice p free copy cover := by
  let copies := if names.contains "模仿犯" then (names.erase "模仿犯").map some else [none]
  have hc : copy ∈ copies ↔ CopyChoice names copy := by
    by_cases hm : "模仿犯" ∈ names
    · simp [copies,CopyChoice,hm,nd.mem_erase_iff,and_assoc,and_left_comm]
    · simp [copies,CopyChoice,hm]
  let choices := fun target : Option String =>
    if p.m != "BTX+" || free.isEmpty then [(target,(none : Option String))] else
      let targets := if target.any free.contains then "模仿犯" :: free else free
      targets.map fun t => (target,some t)
  have ht (target : Option String) :
      (copy,cover) ∈ choices target ↔ target = copy ∧ CoverChoice p free copy cover := by
    by_cases hn : p.m ≠ "BTX+" ∨ free = []
    · simp only [choices,CoverChoice,Bool.or_eq_true,bne_iff_ne,List.isEmpty_iff,
        if_pos hn,List.mem_singleton,Prod.mk.injEq]
      exact and_congr eq_comm Iff.rfl
    · simp only [choices,CoverChoice,Bool.or_eq_true,bne_iff_ne,List.isEmpty_iff,
        if_neg hn,List.mem_map,Prod.mk.injEq,targets_iff]
      constructor
      · rintro ⟨x,hx,rfl,h⟩
        exact ⟨rfl,x,hx,h⟩
      · rintro ⟨rfl,x,hx,h⟩
        exact ⟨x,hx,rfl,h⟩
  change (copy,cover) ∈ copies.flatMap choices ↔ _
  simp only [List.mem_flatMap,ht,← hc]
  constructor
  · rintro ⟨_,h,rfl,hcover⟩
    exact ⟨h,hcover⟩
  · rintro ⟨h,hcover⟩
    exact ⟨copy,h,rfl,hcover⟩

end Inverse.CastingPlan
