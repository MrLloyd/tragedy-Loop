import Inverse.PagingRadix

/-! 首盘直接分页的正确性，见 docs/inverse/shared-checks.md。
    证明用虚拟全表标记每一个候选位置，执行入口只计算页内下标。 -/
namespace Inverse.Opening
open Lean

/-- 下标生成失败以 none 占位。此表只用于规格和证明，不在 page 中求值。 -/
def virtual (b : Board) (bs : List Block) : List (Option String) :=
  bs.flatMap fun block =>
    (List.range block.size).map fun i => (configuration b block i).map Json.compress

private theorem range_slice (size offset limit : Nat) :
    ((List.range size).drop offset).take limit =
      List.range' offset (min limit (size - offset)) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_take, List.getElem_drop, List.getElem_range, List.getElem_range',
    Nat.one_mul]

/-- 保留相同的次序、重复项与错误位置，包含越过末尾及跨块的区间。 -/
theorem pageSlice_eq (b : Board) (bs : List Block) (offset limit : Nat) :
    pageSlice b bs offset limit = ((virtual b bs).drop offset).take limit := by
  induction bs generalizing offset limit with
  | nil => simp [pageSlice,virtual]
  | cons block rest ih =>
    rw [pageSlice]
    split
    · subst limit
      simp
    · simp only [ih, virtual, List.flatMap_cons, List.drop_append_eq_append_drop,
        List.take_append_eq_append_take, List.length_drop, List.length_map,
        List.length_range, ← List.map_drop, ← List.map_take, range_slice]

private theorem virtual_count (b : Board) (bs : List Block) (start : Nat) :
    bs.foldl (fun n x => n + x.size) start = start + (virtual b bs).length := by
  induction bs generalizing start with
  | nil => simp [virtual]
  | cons block rest ih =>
    rw [List.foldl_cons,ih]
    simp [virtual,Nat.add_assoc]

private theorem collect_iff {α : Type} {xs : List (Option α)} {ys : List α} :
    xs.mapM id = some ys ↔ xs = ys.map some := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases x with
    | none => cases ys <;> simp
    | some x =>
      cases hr : xs.mapM id with
      | none =>
        have bad : ∀ ys : List α, xs ≠ ys.map some := by
          intro ys h
          rw [(ih.mpr h)] at hr
          contradiction
        cases ys <;> simp [hr,bad]
      | some zs => cases ys <;> simp [hr,← ih]

/-- 成功时本页全等于对应的连续区间，total 和 next 以候选下标为单位。 -/
theorem page_spec {b : Board} {bs : List Block} {offset limit : Nat} {p : Page}
    (hb : blocks b = .ok bs) (hp : page b offset limit = .ok p) :
    ((virtual b bs).drop offset).take limit = p.texts.map some ∧
    p.total = (virtual b bs).length ∧
    p.texts.length = min limit (p.total - offset) ∧
    p.next = if offset + limit < p.total then some (offset + limit) else none := by
  unfold page at hp
  split at hp
  · contradiction
  · simp only [hb,pageSlice_eq] at hp
    cases hr : (((virtual b bs).drop offset).take limit).mapM id with
    | none => simp [hr] at hp
    | some out =>
      simp only [hr,Except.ok.injEq,virtual_count b,Nat.zero_add] at hp
      subst p
      have he := collect_iff.mp hr
      have hl := congrArg List.length he.symm
      simp only [List.length_map,List.length_take,List.length_drop] at hl
      refine ⟨he,rfl,hl,?_⟩
      dsimp
      split <;> split <;> first | rfl | congr 1 <;> omega

/-- 虚拟表的任一项都落在某个整页区间内。 -/
private theorem covers {α : Type} {xs : List α} {x : α} {n : Nat} (hn : 0 < n) :
    (∃ i, x ∈ (xs.drop (i*n)).take n) ↔ x ∈ xs := by
  simp only [List.mem_iff_getElem?,List.getElem?_take,List.getElem?_drop]
  constructor
  · rintro ⟨i,j,h⟩
    split at h
    · exact ⟨_,h⟩
    · contradiction
  · rintro ⟨k,h⟩
    refine ⟨k/n,k%n,?_⟩
    rw [if_pos (Nat.mod_lt k hn),Nat.mul_comm,Nat.div_add_mod]
    exact h

theorem virtual_mem {b : Board} {bs : List Block} {w : String} :
    some w ∈ virtual b bs ↔
      ∃ block ∈ bs, ∃ j < block.size, ∃ c, configuration b block j = some c ∧ c.compress = w := by
  have map_iff (x : Option Json) : x.map Json.compress = some w ↔
      ∃ c, x = some c ∧ c.compress = w := Option.map_eq_some
  simp only [virtual,List.mem_flatMap,List.mem_map,List.mem_range,map_iff]

/-- 正页长、全部页均生成成功时，直接遍历命中每个成功构造的块内下标。 -/
theorem pages_iff {b : Board} {bs : List Block} {n : Nat} {w : String}
    (hb : blocks b = .ok bs) (hn : 0 < n)
    (ok : ∀ i, ∃ p, page b (i*n) n = .ok p) :
    (∃ i p, page b (i*n) n = .ok p ∧ w ∈ p.texts) ↔
      ∃ block ∈ bs, ∃ j < block.size, ∃ c, configuration b block j = some c ∧ c.compress = w := by
  rw [← virtual_mem,← covers hn]
  constructor
  · rintro ⟨i,p,hp,hw⟩
    exact ⟨i,(page_spec hb hp).1.symm ▸ List.mem_map_of_mem (f := some) hw⟩
  · rintro ⟨i,hi⟩
    obtain ⟨p,hp⟩ := ok i
    rw [(page_spec hb hp).1] at hi
    exact ⟨i,p,hp,by simpa using hi⟩

/-- 只取一个下标时，其余位置的生成失败不影响这份制作。 -/
theorem singleton_pages_iff {b : Board} {bs : List Block} {w : String}
    (hb : blocks b = .ok bs) :
    (∃ i p, page b i 1 = .ok p ∧ w ∈ p.texts) ↔
      ∃ block ∈ bs, ∃ j < block.size, ∃ c, configuration b block j = some c ∧ c.compress = w := by
  rw [← virtual_mem]
  constructor
  · rintro ⟨i,p,hp,hw⟩
    apply (covers (n := 1) (by decide)).mp
    refine ⟨i,?_⟩
    rw [Nat.mul_one,(page_spec hb hp).1]
    exact List.mem_map_of_mem hw
  · intro hw
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hw
    have read : (pageSlice b bs i 1).mapM id = some [w] := by
      rw [pageSlice_eq,List.take_one,List.head?_drop,hi]
      rfl
    refine ⟨i,?_⟩
    simp [page,hb,read]

private theorem collect_ok {xs : List (Option String)} :
    (∃ ys, xs.mapM id = some ys) ↔ none ∉ xs := by
  simp only [collect_iff]
  constructor
  · rintro ⟨ys,rfl⟩
    simp
  · induction xs with
    | nil => exact fun _ => ⟨[],rfl⟩
    | cons x xs ih =>
      intro h
      obtain ⟨ys,hy⟩ := ih (fun h' => h (List.mem_cons_of_mem x h'))
      cases x with
      | none => exact False.elim (h List.mem_cons_self)
      | some x => exact ⟨x :: ys,by simp [hy]⟩

private theorem page_success {b : Board} {bs : List Block} {offset limit : Nat}
    (hb : blocks b = .ok bs) (hn : 0 < limit) :
    (∃ p, page b offset limit = .ok p) ↔
      none ∉ ((virtual b bs).drop offset).take limit := by
  rw [← collect_ok,← pageSlice_eq]
  simp only [page,if_neg (Nat.ne_of_gt hn),hb]
  cases (pageSlice b bs offset limit).mapM id <;> simp

/-- 全部请求页成功与每个块内下标能够组装等价，无需检查越过末尾的页。 -/
theorem pages_success_iff {b : Board} {bs : List Block} {n : Nat}
    (hb : blocks b = .ok bs) (hn : 0 < n) :
    (∀ i, ∃ p, page b (i*n) n = .ok p) ↔
      ∀ block ∈ bs, ∀ j < block.size, ∃ c, configuration b block j = some c := by
  simp only [page_success hb hn, ← not_exists, covers hn]
  have absent (x : Option Json) : x.map Json.compress = none ↔ x = none := by
    cases x <;> simp
  simp only [virtual,List.mem_flatMap,List.mem_map,List.mem_range,absent,
    not_exists,not_and,← Option.ne_none_iff_exists']

/-- 整页并集消去全局及块内下标，只留下名单、规则方案和制作选项。 -/
theorem pages_structural_iff {b : Board} {bs : List Block} {ps : List CastingPlan.Plan}
    {n : Nat} {w : String} (hb : blocks b = .ok bs) (hp : CastingPlan.plans b.m = .ok ps)
    (hn : 0 < n) (ok : ∀ i, ∃ p, page b (i*n) n = .ok p) :
    (∃ i p, page b (i*n) n = .ok p ∧ w ∈ p.texts) ↔
      ∃ r ∈ rosters b, ∃ p ∈ ps, ∃ c, Constructed b r p c ∧ c.compress = w :=
  (pages_iff hb hn ok).trans (generated_iff hb hp)

end Inverse.Opening
