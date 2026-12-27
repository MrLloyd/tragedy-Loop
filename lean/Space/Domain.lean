import Space.Grid

/-! 数据只含有限值、列、约束和子域。索引算法不识别任何业务键。 -/
namespace Rule.Space

variable {α : Type}

/-- 约束按 0 起始坐标读取，未绑定的坐标不能相等或互异。 -/
inductive Test (α : Type) where
  | allow (i : Nat) (values : List α)
  | eq (i j : Nat)
  | ne (i j : Nat)
  | forbid (pattern : List (Nat × α))
  deriving Repr, DecidableEq

def Test.holds [DecidableEq α] (v : List α) : Test α → Bool
  | .allow i xs => v[i]?.any xs.contains
  | .eq i j => v[i]?.isSome && v[i]? == v[j]?
  | .ne i j => v[i]?.isSome && v[j]?.isSome && v[i]? != v[j]?
  | .forbid ps => !ps.all (fun p => v[p.1]? == some p.2)

def passes [DecidableEq α] (tests : List (Test α)) (v : List α) : Bool :=
  tests.all (Test.holds v)

/-- 过滤按候选的原顺序扫描，找到目标序号立即返回。
    get 只由下面的 nth? 递归提供，既非规则数据也非对外接口。 -/
private def seek [DecidableEq α] (get : Nat → Option (List α)) (tests : List (Test α)) :
    Nat → Nat → Nat → Option (List α)
  | 0, _, _ => none
  | n+1, off, i =>
    match get off with
    | none => none
    | some v =>
      if passes tests v then
        match i with
        | 0 => some v
        | k+1 => seek get tests n (off+1) k
      else seek get tests n (off+1) i

private theorem seek_eq [DecidableEq α] (xs : List (List α)) (tests : List (Test α))
    (n off i : Nat) (h : off+n = xs.length) :
    seek (fun j => xs[j]?) tests n off i = ((xs.drop off).filter (passes tests))[i]? := by
  induction n generalizing off i with
  | zero => simp [seek,List.drop_eq_nil_of_le (show xs.length ≤ off by omega)]
  | succ n ih =>
    have lt : off < xs.length := by omega
    rw [seek,List.drop_eq_getElem_cons lt,List.getElem?_eq_getElem lt,List.filter_cons]
    cases p : passes tests xs[off] <;> cases i <;>
      simp [p,ih (off+1) _ (by omega)]

inductive Domain (α : Type) where
  | rows (xs : List (List α))
  | choose (n : Nat) (xs : List α)
  | inject (n : Nat) (xs : List α)
  | grid (columns : List (List α))
  | power (n : Nat) (xs : List α)
  | cross (left right : Domain α)
  | sum (left right : Domain α)
  | screen (base : Domain α) (tests : List (Test α))
  deriving Repr, DecidableEq

namespace Domain

variable [DecidableEq α]

/-- 对照用完整展开。选择与单射以集合为输入，保留首次出现次序。
    sum 在使用处用分支号标注非互斥的值，防止混淆不同来源。 -/
def enumerate : Domain α → List (List α)
  | .rows xs => xs
  | .choose n xs => selections n (uniq xs)
  | .inject n xs => injections n (uniq xs)
  | .grid cols => product cols
  | .power n xs => product (List.replicate n xs)
  | .cross d e =>
    let ys := e.enumerate
    d.enumerate.flatMap fun x => ys.map (x ++ ·)
  | .sum d e => d.enumerate ++ e.enumerate
  | .screen d tests => d.enumerate.filter (passes tests)

/-- 按输入值检测成员，定长词、组合、单射和积不展开全集。 -/
def accepts : Domain α → List α → Bool
  | .rows xs, v => xs.contains v
  | .choose n xs, v => v.length == n && v.isSublist (uniq xs)
  | .inject n xs, v => v.length == n && decide v.Nodup && v.all xs.contains
  | .grid cols, v => fits cols v
  | .power n xs, v => v.length == n && v.all xs.contains
  | .cross d e, v =>
    (List.range (v.length+1)).any fun k => d.accepts (v.take k) && e.accepts (v.drop k)
  | .sum d e, v => d.accepts v || e.accepts v
  | .screen d tests, v => d.accepts v && passes tests v

theorem accepts_iff (d : Domain α) (v : List α) :
    d.accepts v ↔ v ∈ d.enumerate := by
  induction d generalizing v with
  | rows xs => simp [accepts,enumerate]
  | choose n xs => simp [accepts,enumerate,mem_selections,List.isSublist_iff_sublist]
  | inject n xs =>
    simp [accepts,enumerate,mem_injections _ _ _ (nodup_uniq xs),List.subset_def,and_assoc]
  | grid cols => exact fits_iff cols v
  | power n xs => simp [accepts,enumerate,power_iff,List.subset_def]
  | cross d e hd he =>
    rw [enumerate, append_iff]
    simp [accepts,hd,he]
  | sum d e hd he => simp [accepts,enumerate,hd,he]
  | screen d tests ih => simp [accepts,enumerate,ih]

def card : Domain α → Nat
  | .rows xs => xs.length
  | .choose n xs => binom (uniq xs).length n
  | .inject n xs => falling (uniq xs).length n
  | .grid cols => productSize cols
  | .power n xs => xs.length ^ n
  | .cross d e => d.card * e.card
  | .sum d e => d.card + e.card
  | .screen d ts => (d.enumerate.filter (passes ts)).length

theorem card_eq (d : Domain α) : d.card = d.enumerate.length := by
  induction d with
  | rows xs => rfl
  | choose n xs => exact (selections_length _ _).symm
  | inject n xs => exact (injections_length _ _).symm
  | grid cols => exact (product_length _).symm
  | power n xs => simp [card,enumerate,product_length,product_size_power]
  | cross d e hd he =>
    simp only [card,enumerate,hd,he]
    exact (uniform_length _ _ _ (by simp)).symm
  | sum d e hd he => simp [card,enumerate,hd,he]
  | screen d tests ih => rfl

def nth? : Domain α → Nat → Option (List α)
  | .rows xs, i => xs[i]?
  | .choose n xs, i => selectionAt n (uniq xs) i
  | .inject n xs, i => injectionAt n (uniq xs) i
  | .grid cols, i => productAt cols i
  | .power n xs, i => wordAt xs n i
  | .cross d e, i =>
    let k := e.card
    (d.nth? (i/k)).bind fun x => (e.nth? (i%k)).map (x ++ ·)
  | .sum d e, i => if i < d.card then d.nth? i else e.nth? (i-d.card)
  | .screen d ts, i => seek d.nth? ts d.card 0 i

theorem nth_eq (d : Domain α) (i : Nat) : d.nth? i = d.enumerate[i]? := by
  induction d generalizing i with
  | rows xs => rfl
  | choose n xs => exact selectionAt_eq _ _ _
  | inject n xs => exact injectionAt_eq _ _ _
  | grid cols => exact productAt_eq _ _
  | power n xs => exact wordAt_eq _ _ _
  | cross d e hd he =>
    simp only [nth?,enumerate,hd,he,card_eq]
    rw [uniform_index _ _ e.enumerate.length (by simp) i]
    simp only [List.getElem?_map]
  | sum d e hd he => simp [nth?,enumerate,List.getElem?_append,hd,he,card_eq]
  | screen d ts ih =>
    have eq : d.nth? = fun i => d.enumerate[i]? := funext ih
    rw [nth?,eq,card_eq,seek_eq _ _ _ _ _ (by simp),List.drop_zero]
    rfl

theorem nth_mem (d : Domain α) (v : List α) :
    d.accepts v ↔ ∃ i, d.nth? i = some v := by
  simp only [accepts_iff,nth_eq,List.mem_iff_getElem?]

theorem nonempty_iff (d : Domain α) : (∃ v, d.accepts v) ↔ 0 < d.card := by
  rw [card_eq,List.length_pos_iff]
  simp only [accepts_iff]
  exact ⟨fun ⟨_,h⟩ => List.ne_nil_of_mem h,List.exists_mem_of_ne_nil _⟩

/-- 请求页无须提前获知完整基数。域耗尽或页满即返回。 -/
def page (d : Domain α) (offset size : Nat) : List (List α) :=
  match size with
  | 0 => []
  | n+1 => match d.nth? offset with
    | none => []
    | some x => x :: d.page (offset+1) n

theorem page_eq (d : Domain α) (offset size : Nat) :
    d.page offset size = (d.enumerate.drop offset).take size := by
  induction size generalizing offset with
  | zero => simp [page]
  | succ n ih =>
    rw [page,nth_eq]
    by_cases lt : offset < d.enumerate.length
    · rw [List.getElem?_eq_getElem lt,List.drop_eq_getElem_cons lt,List.take_succ_cons]
      simp [ih]
    · have le := Nat.le_of_not_gt lt
      rw [List.getElem?_eq_none le,List.drop_eq_nil_of_le le]
      simp

theorem page_join (d : Domain α) (offset a b : Nat) :
    d.page offset a ++ d.page (offset+a) b = d.page offset (a+b) := by
  simp only [page_eq,List.take_add,List.drop_drop]

theorem page_all (d : Domain α) : d.page 0 d.card = d.enumerate := by
  rw [page_eq,card_eq,List.drop_zero,List.take_length]

theorem nth_none_iff (d : Domain α) (i : Nat) : d.nth? i = none ↔ d.card ≤ i := by
  rw [nth_eq,card_eq,List.getElem?_eq_none_iff]

end Domain
end Rule.Space
