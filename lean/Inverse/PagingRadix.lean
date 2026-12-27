import Inverse.Opening

/-! 见 docs/inverse/shared-checks.md 的块内下标与逐日选项证明。 -/
namespace Inverse.Opening
open Lean

/-- 左因子变化最快。任一因子为零时两边都没有元素。 -/
theorem radix_bound {i a b : Nat} :
    i < a * b ↔ i % a < a ∧ i / a < b := by
  by_cases h : a = 0
  · simp [h]
  have ha := Nat.pos_of_ne_zero h
  rw [Nat.div_lt_iff_lt_mul ha,Nat.mul_comm b, and_iff_right (Nat.mod_lt i ha)]

theorem radix_encode {x a : Nat} (hx : x < a) (y : Nat) :
    (x + a*y) % a = x ∧ (x + a*y) / a = y := by
  have ha := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.add_mul_div_left x y ha,
    Nat.div_eq_of_lt hx,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem radix_exists (a b : Nat) (P : Nat → Nat → Prop) :
    (∃ i < a*b, P (i%a) (i/a)) ↔ ∃ x < a, ∃ y < b, P x y := by
  constructor
  · rintro ⟨i,hi,h⟩
    obtain ⟨hx,hy⟩ := radix_bound.mp hi
    exact ⟨_,hx,_,hy,h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨hm,hd⟩ := radix_encode hx y
    exact ⟨x+a*y,radix_bound.mpr (by rw [hm,hd]; exact ⟨hx,hy⟩),by rw [hm,hd]; exact h⟩

private theorem product_mul (rows : List (List Json)) (n : Nat) :
    rows.foldl (fun acc vs => acc * vs.length) n = n * productSize rows := by
  induction rows generalizing n with
  | nil => simp [productSize]
  | cons vs rest ih =>
    simp only [productSize,List.foldl_cons,Nat.one_mul]
    rw [ih (n*vs.length),ih vs.length,Nat.mul_assoc]

theorem product_cons (vs : List Json) (rest : List (List Json)) :
    productSize (vs :: rest) = vs.length * productSize rest := by
  unfold productSize
  rw [List.foldl_cons,Nat.one_mul,product_mul]
  rfl

/-- 逐日各取一项，同一天的选项表对齐同一天的事件；空日历只有一种。 -/
inductive Picks : List (List Json) → List Json → Prop where
  | nil : Picks [] []
  | cons {x xs vs rest} : x ∈ vs → Picks rest xs → Picks (vs :: rest) (x :: xs)

private theorem calendar_cons (vs : List Json) (rest : List (List Json)) (i : Nat)
    (cal : List Json) :
    calendarAt (vs :: rest) i = some cal ↔
      ∃ x, vs[i%vs.length]? = some x ∧
      ∃ xs, calendarAt rest (i/vs.length) = some xs ∧ x :: xs = cal := by
  simp [calendarAt,Bind.bind,Option.bind_eq_some,Pure.pure]

theorem calendar_total {rows : List (List Json)} {i : Nat} (hi : i < productSize rows) :
    ∃ cal, calendarAt rows i = some cal := by
  induction rows generalizing i with
  | nil =>
    change i < 1 at hi
    have h : i = 0 := by omega
    exact ⟨[],by simp [calendarAt,h]⟩
  | cons vs rest ih =>
    rw [product_cons,radix_bound] at hi
    obtain ⟨xs,hxs⟩ := ih hi.2
    exact ⟨_,(calendar_cons ..).mpr ⟨_,List.getElem?_eq_getElem hi.1,xs,hxs,rfl⟩⟩

theorem calendar_iff {rows : List (List Json)} {cal : List Json} :
    (∃ i < productSize rows, calendarAt rows i = some cal) ↔ Picks rows cal := by
  induction rows generalizing cal with
  | nil =>
    constructor
    · rintro ⟨i,hi,h⟩
      change i < 1 at hi
      have h0 : i = 0 := by omega
      simp [calendarAt,h0] at h
      subst cal
      exact .nil
    · intro h
      cases h
      exact ⟨0,Nat.zero_lt_one,rfl⟩
  | cons vs rest ih =>
    rw [product_cons]
    constructor
    · rintro ⟨i,hi,h⟩
      obtain ⟨x,hx,xs,hxs,rfl⟩ := (calendar_cons ..).mp h
      exact .cons (List.mem_iff_getElem?.mpr ⟨_,hx⟩)
        (ih.mp ⟨_,(radix_bound.mp hi).2,hxs⟩)
    · intro h
      cases h with
      | cons hx hxs =>
        obtain ⟨u,hu,he⟩ := List.mem_iff_getElem.mp hx
        obtain ⟨v,hv,hvs⟩ := ih.mpr hxs
        obtain ⟨hm,hd⟩ := radix_encode hu v
        refine ⟨u + vs.length * v,radix_bound.mpr (by rw [hm,hd]; exact ⟨hu,hv⟩),
          (calendar_cons ..).mpr ?_⟩
        rw [hm, hd]
        exact ⟨_,by rw [List.getElem?_eq_getElem hu,he],_,hvs,rfl⟩

/-- 分拆实际使用的五个坐标，依次为日历、轮、日、领地、身份分配。 -/
theorem coordinates_iff (C L D T P : Nat) (Q : Nat → Nat → Nat → Nat → Nat → Prop) :
    (∃ i < C*L*D*T*P, Q (i%C) (i/C%L) (i/C/L%D) (i/C/L/D%T) (i/C/L/D/T)) ↔
      ∃ c < C, ∃ l < L, ∃ d < D, ∃ t < T, ∃ p < P, Q c l d t p := by
  simp only [Nat.mul_assoc]
  rw [radix_exists C (L*(D*(T*P))) (fun c u => Q c (u%L) (u/L%D) (u/L/D%T) (u/L/D/T))]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [radix_exists L (D*(T*P)) (fun l v => Q c l (v%D) (v/D%T) (v/D/T))]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  rw [radix_exists D (T*P) (fun d w => Q c l d (w%T) (w/T))]
  exact exists_congr fun d => and_congr_right fun _ => radix_exists T P (Q c l d)

/-- 块的缓存长度必须等于实际因子积。 -/
def Factors (k : Block) : Prop :=
  k.calendars = productSize k.roster.calendar ∧
  k.size = k.calendars * k.roster.loops * k.roster.days * k.roster.territory *
    CastingPlan.size (k.roster.places.map Prod.fst) k.plan

/-- 实际枚举的块恰为各名单与规则方案中因子积非零者。 -/
theorem blocks_iff {b : Board} {bs : List Block} {plans : List CastingPlan.Plan} {k : Block}
    (hb : blocks b = .ok bs) (hp : CastingPlan.plans b.m = .ok plans) :
    k ∈ bs ↔ k.roster ∈ rosters b ∧ k.plan ∈ plans ∧ Factors k ∧ k.size ≠ 0 := by
  simp only [blocks,hp,Bind.bind,Except.bind] at hb
  cases hempty : plans.isEmpty with
  | true => simp [hempty] at hb
  | false =>
    simp only [hempty,Bool.false_eq_true,if_false,Pure.pure,Except.pure,Except.ok.injEq] at hb
    subst bs
    simp only [List.mem_flatMap,List.mem_filterMap]
    constructor
    · rintro ⟨r,hr,p,hp',he⟩
      split at he
      · contradiction
      · rename_i hsize
        cases he
        exact ⟨hr,hp',⟨rfl,rfl⟩,by simpa using hsize⟩
    · rintro ⟨hr,hp',⟨hc,hs⟩,hn⟩
      refine ⟨_,hr,_,hp',?_⟩
      rw [← hc,← hs]
      simp [hn]

theorem block_factors {b : Board} {bs : List Block} {k : Block}
    (hb : blocks b = .ok bs) (hk : k ∈ bs) : Factors k := by
  cases hp : CastingPlan.plans b.m with
  | error => simp [blocks,hp,Bind.bind,Except.bind] at hb
  | ok ps => exact ((blocks_iff hb hp).mp hk).2.2.1

/-- 结构选择独立于下标表示。分配器内部的排列枚举由 CastingPlan 负责。 -/
def Constructed (b : Board) (r : Roster) (p : CastingPlan.Plan) (c : Json) : Prop :=
  ∃ cal, Picks r.calendar cal ∧
    ∃ l < r.loops, ∃ d < r.days, ∃ t < r.territory,
    ∃ j < CastingPlan.size (r.places.map Prod.fst) p,
    ∃ dist, CastingPlan.get? (r.places.map Prod.fst) p j = some dist ∧
      assemble b r cal l d t dist = some c

/-- 对实际组装程序的双向刻画，包括空积和零因子情形。 -/
theorem configuration_iff {b : Board} {k : Block} {c : Json} (hf : Factors k) :
    (∃ i < k.size, configuration b k i = some c) ↔ Constructed b k.roster k.plan c := by
  let r := k.roster
  let Q := fun a l d t j =>
    ∃ cal, calendarAt r.calendar a = some cal ∧
    ∃ dist, CastingPlan.get? (r.places.map Prod.fst) k.plan j = some dist ∧
      assemble b r cal l d t dist = some c
  have eq (i : Nat) : configuration b k i = some c ↔
      Q (i%k.calendars) (i/k.calendars%r.loops) (i/k.calendars/r.loops%r.days)
        (i/k.calendars/r.loops/r.days%r.territory) (i/k.calendars/r.loops/r.days/r.territory) := by
    simp only [Q,r,configuration,Bind.bind,Option.bind_eq_some]
  simp only [eq,hf.2]
  rw [coordinates_iff _ _ _ _ _ Q]
  constructor
  · rintro ⟨a,ha,l,hl,d,hd,t,ht,j,hj,cal,hcal,hrest⟩
    exact ⟨cal,calendar_iff.mp ⟨a,hf.1 ▸ ha,hcal⟩,l,hl,d,hd,t,ht,j,hj,hrest⟩
  · rintro ⟨cal,hc,l,hl,d,hd,t,ht,j,hj,hrest⟩
    obtain ⟨a,ha,hcal⟩ := calendar_iff.mpr hc
    exact ⟨a,hf.1.symm ▸ ha,l,hl,d,hd,t,ht,j,hj,cal,hcal,hrest⟩

/-- 删除零大小块不丢失任何一组可组装的选择。 -/
theorem generated_iff {b : Board} {bs : List Block} {ps : List CastingPlan.Plan} {w : String}
    (hb : blocks b = .ok bs) (hp : CastingPlan.plans b.m = .ok ps) :
    (∃ k ∈ bs, ∃ i < k.size, ∃ c, configuration b k i = some c ∧ c.compress = w) ↔
      ∃ r ∈ rosters b, ∃ p ∈ ps, ∃ c, Constructed b r p c ∧ c.compress = w := by
  constructor
  · rintro ⟨k,hk,i,hi,c,hc,hw⟩
    obtain ⟨hr,hp',hf,_⟩ := (blocks_iff hb hp).mp hk
    exact ⟨_,hr,_,hp',c,(configuration_iff hf).mp ⟨i,hi,hc⟩,hw⟩
  · rintro ⟨r,hr,p,hp',c,hc,hw⟩
    let count := productSize r.calendar
    let k : Block := ⟨r,p,count,count * r.loops * r.days * r.territory *
      CastingPlan.size (r.places.map Prod.fst) p⟩
    have hf : Factors k := ⟨rfl,rfl⟩
    obtain ⟨i,hi,he⟩ := (configuration_iff (b := b) (c := c) hf).mpr hc
    have hn : k.size ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
    exact ⟨k,(blocks_iff hb hp).mpr ⟨hr,hp',hf,hn⟩,i,hi,c,he,hw⟩

end Inverse.Opening
