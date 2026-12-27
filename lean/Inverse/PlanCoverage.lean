import Inverse.CastingPlan

/-! 规则方案的覆盖。对应 docs/inverse/construction.md 的有限结构生成。
    使用原始 F2 目录、自带身份和带来源槽的求值。这里只枚举适用附参，
    最终配置是否有密钥等跨字段条件仍由正式 F2 检查。 -/
namespace Inverse.PlanCoverage
open Lean Rule Inverse.CastingPlan

/-! 嵌套循环的成员引理。每层可以报错。只在整个计算成功时，
    由实际 forIn 逐项拆出所有读取值和选择，反向也可逐层合成。 -/
private abbrev Acc := List Plan
private abbrev Step := ForInStep Acc
private abbrev Build (β : Type) := Acc → Result β

private def Generates {β} (p : Plan) (pack : Acc → β) (f : Build β) (P : Prop) : Prop :=
  ∀ acc value, f acc = .ok value →
    ∃ out, value = pack out ∧ (p ∈ out ↔ p ∈ acc ∨ P)

private def read {α β} (source : Result α) (f : α → Build β) : Build β :=
  fun acc => source.bind fun v => f v acc

private def loop {α β} (xs : List α) (pack : Acc → β) (f : α → Build Step) : Build β :=
  fun acc => do
    let out ← forIn xs acc f
    return pack out

private def emit (q : Plan) : Build Step := fun acc => .ok (.yield (q :: acc))

private theorem read_gen {α β} {p : Plan} {pack : Acc → β} {f : α → Build β}
    {P : α → Prop} {v : Result α}
    (h : ∀ x, Generates p pack (f x) (P x)) :
    Generates p pack (read v f) (∃ x, v = .ok x ∧ P x) := by
  intro acc value ok
  cases v with
  | error => contradiction
  | ok x => simpa using h x acc value ok

private theorem loop_gen {α β} {p : Plan} {pack : Acc → β} {f : α → Build Step}
    {P : α → Prop} {xs : List α}
    (h : ∀ x, Generates p ForInStep.yield (f x) (P x)) :
    Generates p pack (loop xs pack f) (∃ x ∈ xs, P x) := by
  induction xs with
  | nil =>
    intro acc value ok
    exact ⟨acc,Except.ok.inj ok.symm,by simp⟩
  | cons x xs ih =>
    intro acc value ok
    unfold loop at ok
    rw [List.forIn_cons] at ok
    cases hv : f x acc with
    | error => rw [hv] at ok; contradiction
    | ok v =>
      obtain ⟨acc',rfl,mem⟩ := h x acc v hv
      rw [hv] at ok
      obtain ⟨out,rfl,m⟩ := ih acc' value ok
      exact ⟨out,rfl,by simp [m,mem,or_assoc]⟩

private theorem emit_gen {p q : Plan} :
    Generates p ForInStep.yield (emit q) (p = q) := by
  intro acc value ok
  exact ⟨q :: acc,Except.ok.inj ok.symm,by simp [or_comm]⟩

def scope (m : String) : Row := [("m", .key "模组" m)]

def ruleRow (v : V) : Result (String × Bool) := do
  let .pair _ (.pair (.key _ k) (.pair (.b y) _)) := v | throw "模组规则目录格式错误"
  return (k,y)

def roleRow (v : V) : Result String := do
  let .pair _ (.pair _ (.pair (.key _ k) _)) := v | throw "模组身份目录格式错误"
  return k

def suppliedRow (v : V) : Result String := do
  let .key _ k := v | throw "自带身份格式错误"
  return k

def ys (rules : List (String × Bool)) := (rules.filter Prod.snd).map Prod.fst
def xs (rules : List (String × Bool)) := (rules.filter fun a => !a.2).map Prod.fst

def orders (m : String) (catalog : List String) : List (List String) :=
  catalog.flatMap fun first =>
    if m == "FS" then [[first]] else (catalog.erase first).map fun second => [first,second]

def counts (x : List String) : List (Option Nat) :=
  if x.contains "FS.R5" then [some 0,some 1,some 2] else [none]

def alternates (catalog : List String) (y : String) (x : List String) : List (Option String) :=
  if x.contains "WM.R11" then (catalog.erase y).map some else [none]

def additions (x supplied : List String) : List (Option String) :=
  none :: (if x.contains "LL.R9" then
    (["杀手","主谋","因果残片"].filter fun k => !supplied.contains k).map some else [])

def outside (m : String) (roles supplied : List String) : List String :=
  roles.filter fun k =>
    k != "平民" && !supplied.contains k && !(m == "BTX+" && k == "因果残片")

def candidate (m y : String) (x : List String) (b : Option Nat) (added y2 : Option String)
    (slots : List Slot) (roles supplied : List String) : Plan :=
  ⟨m,y,x,field "b" b ++ field "added" added ++ field "y2" y2,slots,outside m roles supplied,added⟩

private def build (m : String) : Build Acc :=
  read (check Casting.schema 0 Casting.library) fun _ =>
  read (rows (scope m) Casting.rules) fun rawRules =>
  read (rawRules.mapM ruleRow) fun rules =>
  read (rows (scope m) Casting.identities) fun rawRoles =>
  read (rawRoles.mapM roleRow) fun roles =>
  loop (ys rules) List.reverse fun y =>
  loop (orders m (xs rules)) .yield fun x =>
  loop (counts x) .yield fun b =>
  let basis := makeBasis (scope m) y x b
  read (rows basis Casting.supplied) fun rawSupplied =>
  read (rawSupplied.mapM suppliedRow) fun supplied =>
  loop (additions x supplied) .yield fun added =>
  read (rows (addField basis added) Casting.slots) fun rawSlots =>
  read (rawSlots.mapM readSlot) fun slots =>
  loop (alternates (ys rules) y x) .yield fun y2 =>
  emit (candidate m y x b added y2 slots roles supplied)

/-- 循环与原始实现按定义相等，包括所有出错路径及写入顺序。 -/
private theorem build_eq (m : String) : build m [] = originalPlans m := by rfl

/-- 为每一层列出求值证据和选择。无须预先给出未选择分支的读取结果。 -/
def Enumerated (m : String) (p : Plan) : Prop :=
  ∃ u, check Casting.schema 0 Casting.library = .ok u ∧
  ∃ rawRules, rows (scope m) Casting.rules = .ok rawRules ∧
  ∃ rules, rawRules.mapM ruleRow = .ok rules ∧
  ∃ rawRoles, rows (scope m) Casting.identities = .ok rawRoles ∧
  ∃ roles, rawRoles.mapM roleRow = .ok roles ∧
  ∃ y ∈ ys rules, ∃ x ∈ orders m (xs rules), ∃ b ∈ counts x,
  ∃ rawSupplied, rows (makeBasis (scope m) y x b) Casting.supplied = .ok rawSupplied ∧
  ∃ supplied, rawSupplied.mapM suppliedRow = .ok supplied ∧
  ∃ added ∈ additions x supplied,
  ∃ rawSlots, rows (addField (makeBasis (scope m) y x b) added) Casting.slots = .ok rawSlots ∧
  ∃ slots, rawSlots.mapM readSlot = .ok slots ∧
  ∃ y2 ∈ alternates (ys rules) y x,
    p = candidate m y x b added y2 slots roles supplied

private theorem generates (m : String) (p : Plan) :
    Generates p List.reverse (build m) (Enumerated m p) := by
  unfold build Enumerated
  repeat' first | (apply read_gen; intro) | (apply loop_gen; intro)
  exact emit_gen

theorem original_iff {m ps p} (ok : originalPlans m = .ok ps) :
    p ∈ ps ↔ Enumerated m p := by
  obtain ⟨out,rfl,h⟩ := generates m p [] ps ((build_eq m).trans ok)
  simpa using h

theorem plans_iff {m ps p} (ok : plans m = .ok ps) :
    p ∈ ps ↔ Enumerated m p :=
  original_iff ((plans_eq m).symm.trans ok)

/-- F2 的目录条件。副线保留原顺序，不把反序与原序合并。 -/
def Ordered (m : String) (catalog x : List String) : Prop :=
  x.length = (if m = "FS" then 1 else 2) ∧ x.Nodup ∧ x ⊆ catalog

def Count (x : List String) (b : Option Nat) : Prop :=
  if "FS.R5" ∈ x then ∃ n, b = some n ∧ n ≤ 2 else b = none

def Alternate (catalog : List String) (y : String) (x : List String) (y2 : Option String) : Prop :=
  if "WM.R11" ∈ x then ∃ z ∈ catalog, z ≠ y ∧ y2 = some z else y2 = none

def Addition (x supplied : List String) (added : Option String) : Prop :=
  added = none ∨ "LL.R9" ∈ x ∧
    ∃ k ∈ ["杀手","主谋","因果残片"], k ∉ supplied ∧ added = some k

theorem ordered_mem {m catalog x} (h : Ordered m catalog x) : x ∈ orders m catalog := by
  obtain ⟨len,distinct,sub⟩ := h
  cases x with
  | nil => split at len <;> contradiction
  | cons a rest =>
    refine List.mem_flatMap.mpr ⟨a,sub List.mem_cons_self,?_⟩
    by_cases fs : m = "FS"
    · simp [fs] at len
      simp [fs,len]
    · cases rest with
      | nil => simp [fs] at len
      | cons b tail =>
        simp [fs] at len
        subst tail
        have ne : b ≠ a := Ne.symm (by simpa using distinct)
        have mb : b ∈ catalog.erase a :=
          (List.mem_erase_of_ne ne).mpr (sub (by simp))
        simp [fs,mb]

theorem count_iff {x b} : b ∈ counts x ↔ Count x b := by
  by_cases h : "FS.R5" ∈ x
  · cases b with
    | none => simp [counts,Count,h,List.contains_iff_mem]
    | some n => simp [counts,Count,h,List.contains_iff_mem]; omega
  · simp [counts,Count,h,List.contains_iff_mem]

theorem alternate_mem {catalog y x y2} (h : Alternate catalog y x y2) :
    y2 ∈ alternates catalog y x := by
  by_cases wm : "WM.R11" ∈ x
  · rw [Alternate,if_pos wm] at h
    obtain ⟨z,hz,ne,rfl⟩ := h
    simp [alternates,List.contains_iff_mem,wm,List.mem_erase_of_ne ne,hz]
  · simp [alternates,Alternate,List.contains_iff_mem,wm] at h ⊢
    exact h

theorem addition_iff {x supplied added} :
    added ∈ additions x supplied ↔ Addition x supplied added := by
  by_cases ll : "LL.R9" ∈ x
  · simp only [additions,List.mem_cons,List.contains_iff_mem,ll,if_true,
      List.mem_map,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,Addition,true_and]
    simp only [and_assoc,eq_comm]
  · simp [additions,Addition,ll,List.contains_iff_mem]

/-- 用 Casting.library 求值并按列解码。 -/
def table {α} (r : Row) (e : E) (decode : V → Result α) : Result (List α) :=
  (rows r e).bind fun raw => raw.mapM decode

private theorem table_ok {α} {r : Row} {e : E} {decode : V → Result α} {vals : List α} :
    table r e decode = .ok vals ↔
      ∃ raw, rows r e = .ok raw ∧ raw.mapM decode = .ok vals := by
  unfold table
  cases rows r e <;> simp [Except.bind]

/-- F2 制作的规则、附参与身份槽条件。使用未经任何剪枝的原始规则表达。 -/
def Eligible (m : String) (p : Plan) : Prop :=
  ∃ rules, table (scope m) Casting.rules ruleRow = .ok rules ∧
  ∃ roles, table (scope m) Casting.identities roleRow = .ok roles ∧
  ∃ y ∈ ys rules, ∃ x, Ordered m (xs rules) x ∧ ∃ b, Count x b ∧
  ∃ supplied, table (makeBasis (scope m) y x b) Casting.supplied suppliedRow = .ok supplied ∧
  ∃ added, Addition x supplied added ∧
  ∃ slots, table (addField (makeBasis (scope m) y x b) added) Casting.slots readSlot = .ok slots ∧
  ∃ y2, Alternate (ys rules) y x y2 ∧
    p = candidate m y x b added y2 slots roles supplied

private theorem checked {m ps} (ok : originalPlans m = .ok ps) :
    ∃ u, check Casting.schema 0 Casting.library = .ok u := by
  rw [← build_eq] at ok
  unfold build read at ok
  cases h : check Casting.schema 0 Casting.library with
  | ok u => exact ⟨u,rfl⟩
  | error => rw [h] at ok; contradiction

theorem original_complete {m ps p} (ok : originalPlans m = .ok ps) (h : Eligible m p) :
    p ∈ ps := by
  obtain ⟨rules,hr,roles,hi,y,hy,x,hx,b,hb,supplied,hs,added,ha,slots,ht,y2,hy2,rfl⟩ := h
  obtain ⟨u,hu⟩ := checked ok
  obtain ⟨rr,hr,hr'⟩ := table_ok.mp hr
  obtain ⟨ri,hi,hi'⟩ := table_ok.mp hi
  obtain ⟨rs,hs,hs'⟩ := table_ok.mp hs
  obtain ⟨rt,ht,ht'⟩ := table_ok.mp ht
  exact (original_iff ok).mpr ⟨u,hu,rr,hr,rules,hr',ri,hi,roles,hi',y,hy,x,ordered_mem hx,
    b,count_iff.mpr hb,rs,hs,supplied,hs',added,addition_iff.mpr ha,rt,ht,slots,ht',
    y2,alternate_mem hy2,rfl⟩

/-- 优化入口继承覆盖性，不要求目录去重，也不预设副线先后顺序。 -/
theorem complete {m ps p} (ok : plans m = .ok ps) (h : Eligible m p) : p ∈ ps :=
  original_complete ((plans_eq m).symm.trans ok) h

/-- 整体成功还蕴含每个实际访问的分支求值成功。循环没有提前退出。 -/
private def All {β} (pack : Acc → β) (f : Build β) (P : Prop) : Prop :=
  ∀ acc value, f acc = .ok value → (∃ out, value = pack out) ∧ P

private theorem read_all {α β} {pack : Acc → β} {f : α → Build β}
    {P : α → Prop} {v : Result α}
    (h : ∀ x, All pack (f x) (P x)) :
    All pack (read v f) (∃ x, v = .ok x ∧ P x) := by
  intro acc value ok
  cases v with
  | error => contradiction
  | ok x => simpa using h x acc value ok

private theorem loop_all {α β} {pack : Acc → β} {f : α → Build Step}
    {P : α → Prop} {xs : List α}
    (h : ∀ x, All ForInStep.yield (f x) (P x)) :
    All pack (loop xs pack f) (∀ x ∈ xs, P x) := by
  induction xs with
  | nil =>
    intro acc value ok
    exact ⟨⟨acc,Except.ok.inj ok.symm⟩,by simp⟩
  | cons x xs ih =>
    intro acc value ok
    unfold loop at ok
    rw [List.forIn_cons] at ok
    cases hv : f x acc with
    | error => rw [hv] at ok; contradiction
    | ok v =>
      obtain ⟨⟨acc',rfl⟩,hx⟩ := h x acc v hv
      rw [hv] at ok
      obtain ⟨out,m⟩ := ih acc' value ok
      exact ⟨out,by simpa using And.intro hx m⟩

private theorem reads (m : String) : All List.reverse (build m) (
    ∃ u, check Casting.schema 0 Casting.library = .ok u ∧
    ∃ rawRules, rows (scope m) Casting.rules = .ok rawRules ∧
    ∃ rules, rawRules.mapM ruleRow = .ok rules ∧
    ∃ rawRoles, rows (scope m) Casting.identities = .ok rawRoles ∧
    ∃ roles, rawRoles.mapM roleRow = .ok roles ∧
    ∀ y ∈ ys rules, ∀ x ∈ orders m (xs rules), ∀ b ∈ counts x,
    ∃ rawSupplied, rows (makeBasis (scope m) y x b) Casting.supplied = .ok rawSupplied ∧
    ∃ supplied, rawSupplied.mapM suppliedRow = .ok supplied ∧
    ∀ added ∈ additions x supplied,
    ∃ rawSlots, rows (addField (makeBasis (scope m) y x b) added) Casting.slots = .ok rawSlots ∧
    ∃ slots, rawSlots.mapM readSlot = .ok slots ∧
    ∀ _ ∈ alternates (ys rules) y x, True) := by
  unfold build
  repeat' first | (apply read_all; intro) | (apply loop_all; intro)
  intro acc value ok
  exact ⟨⟨_,Except.ok.inj ok.symm⟩,trivial⟩

/-- 整个生成过程成功，则正式目录可读，并且每一种 F2 规则选择都能读出
    自带身份和原槽表。得到的每个候选在原列表中出现。 -/
def Covers (m : String) (ps : List Plan) : Prop :=
  ∃ rules, table (scope m) Casting.rules ruleRow = .ok rules ∧
  ∃ roles, table (scope m) Casting.identities roleRow = .ok roles ∧
  ∀ y ∈ ys rules, ∀ x, Ordered m (xs rules) x → ∀ b, Count x b →
  ∃ supplied, table (makeBasis (scope m) y x b) Casting.supplied suppliedRow = .ok supplied ∧
  ∀ added, Addition x supplied added →
  ∃ slots, table (addField (makeBasis (scope m) y x b) added) Casting.slots readSlot = .ok slots ∧
  ∀ y2, Alternate (ys rules) y x y2 → candidate m y x b added y2 slots roles supplied ∈ ps

theorem original_total {m ps} (ok : originalPlans m = .ok ps) : Covers m ps := by
  obtain ⟨_,u,hu,rr,hr,rules,hr',ri,hi,roles,hi',h⟩ :=
    reads m [] ps ((build_eq m).trans ok)
  refine ⟨rules,table_ok.mpr ⟨rr,hr,hr'⟩,roles,table_ok.mpr ⟨ri,hi,hi'⟩,?_⟩
  intro y hy x hx b hb
  obtain ⟨rs,hs,supplied,hs',g⟩ := h y hy x (ordered_mem hx) b (count_iff.mpr hb)
  refine ⟨supplied,table_ok.mpr ⟨rs,hs,hs'⟩,?_⟩
  intro added ha
  obtain ⟨rt,ht,slots,ht',_⟩ := g added (addition_iff.mpr ha)
  refine ⟨slots,table_ok.mpr ⟨rt,ht,ht'⟩,?_⟩
  intro y2 hy2
  exact (original_iff ok).mpr ⟨u,hu,rr,hr,rules,hr',ri,hi,roles,hi',y,hy,x,ordered_mem hx,
    b,count_iff.mpr hb,rs,hs,supplied,hs',added,addition_iff.mpr ha,rt,ht,slots,ht',
    y2,alternate_mem hy2,rfl⟩

theorem total {m ps} (ok : plans m = .ok ps) : Covers m ps :=
  original_total ((plans_eq m).symm.trans ok)

/-- 反向把“删掉一次”读成“不能再选同名项”只需这两个目录分别无重复。 -/
def Distinct (m : String) : Prop :=
  ∀ rules, table (scope m) Casting.rules ruleRow = .ok rules →
    (ys rules).Nodup ∧ (xs rules).Nodup

theorem ordered_of_mem {m catalog x} (unique : catalog.Nodup)
    (h : x ∈ orders m catalog) : Ordered m catalog x := by
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
  by_cases fs : m = "FS"
  · simp [fs] at h
    subst x
    simp [Ordered,fs,ha]
  · simp only [beq_iff_eq,fs,if_false] at h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    have ne : a ≠ b := by rintro rfl; exact unique.not_mem_erase hb
    have hb' : b ∈ catalog := List.erase_subset hb
    simp [Ordered,fs,ha,hb',ne]

theorem alternate_of_mem {catalog y x y2} (unique : catalog.Nodup)
    (h : y2 ∈ alternates catalog y x) : Alternate catalog y x y2 := by
  by_cases wm : "WM.R11" ∈ x
  · simp only [alternates,List.contains_iff_mem,wm,if_true] at h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    rw [Alternate,if_pos wm]
    exact ⟨z,List.erase_subset hz,fun eq => unique.not_mem_erase (eq ▸ hz),rfl⟩
  · simpa [alternates,Alternate,List.contains_iff_mem,wm] using h

/-- 在无重复的正式目录上，成员恰为满足 F2 枚举条件的方案。
    对反向覆盖（合法选择不会遗漏），complete 和 total 不要求目录无重复。 -/
theorem eligible_iff {m ps p} (ok : plans m = .ok ps) (unique : Distinct m) :
    p ∈ ps ↔ Eligible m p := by
  refine ⟨?_,complete ok⟩
  intro mem
  obtain ⟨_,_,rr,hr,rules,hr',ri,hi,roles,hi',y,hy,x,hx,b,hb,rs,hs,supplied,hs',
    added,ha,rt,ht,slots,ht',y2,hy2,rfl⟩ := (plans_iff ok).mp mem
  have catalog := table_ok.mpr ⟨rr,hr,hr'⟩
  obtain ⟨uy,ux⟩ := unique rules catalog
  exact ⟨rules,catalog,roles,table_ok.mpr ⟨ri,hi,hi'⟩,y,hy,x,ordered_of_mem ux hx,
    b,count_iff.mp hb,supplied,table_ok.mpr ⟨rs,hs,hs'⟩,added,addition_iff.mp ha,
    slots,table_ok.mpr ⟨rt,ht,ht'⟩,y2,alternate_of_mem uy hy2,rfl⟩

end Inverse.PlanCoverage
