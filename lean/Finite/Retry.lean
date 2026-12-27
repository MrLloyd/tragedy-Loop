import Calculus.Value

/-! 有效选择的审阅语义。正式规则数据在 Rules/Retry.lean。
    这里的 V 参数取完整请求键、请求方可见的实质决策条件。没有隐藏拒绝类型字段。 -/
namespace Rule.Retry

structure Point where
  ex : Nat
  facts : V
  deriving DecidableEq, Repr

structure Context where
  wm : Bool
  now : Point
  deriving DecidableEq, Repr

/-- 每条原始边的投影。拒绝记在该边产生的条件上，包括跨界的一次。 -/
structure Record where
  after : Point
  refused : Option V
  deriving DecidableEq, Repr

/-- 外层标签仍保存在原始域。自动、抽取、结束和独立响应均取 ⟨false,none⟩。 -/
structure Intent where
  onlyRaise : Bool
  request : Option V
  deriving DecidableEq, Repr

def fixed : Intent := ⟨false, none⟩
def raiseOnly : Intent := ⟨true, none⟩
def ask (key : V) : Intent := ⟨false, some key⟩

def same (c : Context) (r : Record) : Bool :=
  (c.now.facts == r.after.facts) &&
    ((c.now.ex == r.after.ex) || c.wm && decide (30 ≤ c.now.ex) && decide (30 ≤ r.after.ex))

theorem same_iff (c : Context) (r : Record) :
    same c r ↔ c.now.facts = r.after.facts ∧
      (if c.wm then min c.now.ex 30 else c.now.ex) =
      (if c.wm then min r.after.ex 30 else r.after.ex) := by
  cases hm : c.wm <;> simp [same, hm] <;> omega

/-- 独立判据：完整前缀的连续同条件后缀中存在该请求的拒绝。 -/
def refused (c : Context) (history : List Record) (key : V) : Prop :=
  ∃ r ∈ history.reverse.takeWhile (same c), r.refused = some key

def excluded (c : Context) (history : List Record) (intent : Intent) : Prop :=
  (c.wm ∧ 30 ≤ c.now.ex ∧ intent.onlyRaise) ∨
  ((c.wm → 30 ≤ c.now.ex) ∧ ∃ k, intent.request = some k ∧ refused c history k)

def update (c : Context) (key : Option V) (seen : Bool) (r : Record) : Bool :=
  same c r && (seen || key == r.refused)

def scan (c : Context) (key : Option V) (history : List Record) :=
  history.foldl (update c key) false

theorem scan_snoc (c : Context) (k : Option V) (h : List Record) (r : Record) :
    scan c k (h ++ [r]) = update c k (scan c k h) r := by
  simp [scan]

theorem scan_exact (c : Context) (k : V) (history : List Record) :
    scan c (some k) history ↔ refused c history k := by
  suffices ∀ l : List Record, scan c (some k) l.reverse ↔ refused c l.reverse k by
    simpa using this history.reverse
  intro l
  induction l with
  | nil => simp [scan, refused]
  | cons r h ih =>
    rw [List.reverse_cons, scan_snoc]
    unfold refused at *
    cases hx : same c r <;>
      simp [List.takeWhile, update, hx] at *
    rw [ih, eq_comm (a := some k), or_comm]

def keep (c : Context) (h : List Record) (i : Intent) : Bool :=
  c.wm && decide (c.now.ex < 30) ||
    !(c.wm && i.onlyRaise || i.request.isSome && scan c i.request h)

theorem keep_iff (c : Context) (h : List Record) (i : Intent) :
    keep c h i ↔ ¬excluded c h i := by
  rcases i with ⟨a, _ | k⟩ <;> cases hm : c.wm <;> cases a <;>
    by_cases hlt : c.now.ex < 30 <;> simp [keep, excluded, hm, ← scan_exact, hlt, ← Nat.not_lt]

theorem keep_fixed (c : Context) (h : List Record) : keep c h fixed = true := by
  simp [keep_iff, excluded, fixed]

theorem raise_iff (c : Context) (h : List Record) :
    keep c h raiseOnly ↔ (c.wm → c.now.ex < 30) := by
  cases hm : c.wm <;> simp [keep_iff, excluded, raiseOnly, hm]

theorem below (p : Point) (h : List Record) (i : Intent) (h₀ : p.ex < 30) :
    keep ⟨true,p⟩ h i = true := by simp [keep, h₀]

theorem same_point (c : Context) (k : Option V) : same c ⟨c.now, k⟩ = true := by
  simp [same]

theorem registered (c : Context) (history : List Record) (k : V) :
    scan c (some k) (history ++ [⟨c.now, some k⟩]) = true := by
  simp [scan_snoc, update, same_point]

theorem no_retry (c : Context) (h : List Record) (k : V)
    (b : c.wm → 30 ≤ c.now.ex) (hit : scan c (some k) h) :
    keep c h (ask k) = false := by
  cases hm : c.wm
  · simp [keep, ask, hm, hit]
  · simp [keep, ask, hm, hit, Nat.not_lt.mpr (b hm)]

theorem boundary (known k : V) (h : List Record) :
    keep ⟨true,⟨29,known⟩⟩ h (ask k) = true ∧
    keep ⟨true,⟨30,known⟩⟩ (h ++ [⟨⟨30,known⟩, some k⟩]) (ask k) = false := by
  exact ⟨below _ _ _ (by exact Nat.lt_succ_self 29), no_retry _ _ _ (fun _ => Nat.le_refl _) (registered _ _ _)⟩

theorem alternating (c : Context) (h : List Record) (a b : V)
    (bound : c.wm → 30 ≤ c.now.ex) :
    keep c (h ++ [⟨c.now, some a⟩, ⟨c.now, some b⟩]) (ask a) = false := by
  apply no_retry _ _ _ bound
  rw [show h ++ [⟨c.now, some a⟩, ⟨c.now, some b⟩] =
    (h ++ [⟨c.now, some a⟩]) ++ [⟨c.now, some b⟩] by simp]
  rw [scan_snoc, registered]
  simp [update, same_point]

theorem restored (c : Context) (h : List Record) (k : V) (r : Record) (hx : same c r = false) :
    keep c (h ++ [r]) (ask k) = true := by
  simp [keep, ask, scan_snoc, update, hx]

theorem above (h : List Record) (k v : V) (x y : Nat) (hx : 30 ≤ x) (hy : 30 ≤ y) :
    keep ⟨true,⟨y,v⟩⟩ (h ++ [⟨⟨x,v⟩, some k⟩, ⟨⟨y,v⟩,none⟩]) (ask k) = false := by
  apply no_retry _ _ _ (fun _ => hy)
  simp [scan, List.foldl_append, update, same, hx, hy]

/-- 带任意载荷的标签。过滤绝不重写后继、消息、完整历史或私有参数。 -/
structure Offer (α : Type) where
  intent : Intent
  value : α
  deriving DecidableEq, Repr

def effective (c : Context) (h : List Record) (raw : List (Offer α)) :=
  raw.filter fun o => keep c h o.intent

theorem exact_domain (c : Context) (h : List Record) (raw : List (Offer α)) (o : Offer α) :
    o ∈ effective c h raw ↔ o ∈ raw ∧ ¬excluded c h o.intent := by
  simp [effective, keep_iff]

theorem inhabited_domain (c : Context) (h : List Record) (raw : List (Offer α))
    (a : α) (ha : ⟨fixed, a⟩ ∈ raw) :
    ⟨fixed, a⟩ ∈ effective c h raw ∧ effective c h raw ≠ [] := by
  have hm : (⟨fixed, a⟩ : Offer α) ∈ effective c h raw :=
    List.mem_filter.mpr ⟨ha, keep_fixed c h⟩
  exact ⟨hm, List.ne_nil_of_mem hm⟩

/-- 任一投影之前和之后筛选结果相同。投影不改变由可见条件确定的请求类别。 -/
theorem project (c : Context) (h : List Record) (raw : List (Offer α)) (f : α → β) :
    (effective c h raw).map (fun o => Offer.mk o.intent (f o.value)) =
    effective c h (raw.map fun o => Offer.mk o.intent (f o.value)) := by
  induction raw with
  | nil => rfl
  | cons hd tl ih =>
    unfold effective at *
    cases hk : keep c h hd.intent <;> simp [hk, ih]

end Rule.Retry
