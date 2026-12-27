import Finite.Retry
import Rules.Retry
import Calculus.Eval

/-! 对任意历史长度、任意实参，验证统一求值与独立排除判据的一致性。 -/
namespace Rule.Retry
set_option maxRecDepth 4096

def opt (k : Ty) : Option V → V
  | none => .null k
  | some x => .just x

def point (p : Point) : V := .pair (.n p.ex) p.facts
def row (k : Ty) (r : Record) : V := .pair (point r.after) (opt k r.refused)
def input (k t : Ty) (c : Context) (i : Intent) (h : List Record) : V :=
  .pair (.pair (.b c.wm) (point c.now))
    (.pair (.pair (.b i.onlyRaise) (opt k i.request)) (.many .seq (rowTy k t) (h.map (row k))))

private theorem eq_opt (k : Ty) (x y : Option V) :
    (opt k x == opt k y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  cases x <;> cases y <;> simp [opt]

private theorem eq_ex (x y : Nat) : (V.n x == V.n y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp

private theorem eval_hit (lib : Library) (s : Snapshot) (k t : Ty)
    (c : Context) (i : Intent) (h : List Record) (r : Record) (a : Bool) :
    eval lib s [("边", row k r), ("曾拒绝", .b a), ("输入", input k t c i h)] hit =
      .ok (.b (update c i.request a r)) := by
  simp only [hit, wm, intent, now, E.first, E.second, E.eq, E.n, eval, update, same]
  rw [← eq_ex c.now.ex r.after.ex, ← eq_opt k i.request r.refused]
  rfl

private theorem eval_rows (lib : Library) (s : Snapshot) (k t : Ty)
    (c : Context) (i : Intent) (h rows : List Record) (a : Bool) :
    (rows.map (row k)).foldlM
      (fun prev v => eval lib s [("边",v), ("曾拒绝",prev), ("输入",input k t c i h)] hit)
      (.b a) =
    .ok (.b (rows.foldl (update c i.request) a)) := by
  induction rows generalizing a with
  | nil => rfl
  | cons r tail ih =>
    simp only [List.map_cons, List.foldlM_cons, List.foldl_cons, eval_hit]
    exact ih _

private theorem eval_seen (lib : Library) (s : Snapshot) (k t : Ty)
    (c : Context) (i : Intent) (h : List Record) :
    eval lib s [("输入", input k t c i h)] seen =
      .ok (.b (scan c i.request h)) := by
  simp only [seen, history, E.second, E.b, eval]
  exact eval_rows lib s k t c i h h false

theorem eval_allow (lib : Library) (s : Snapshot) (k t : Ty)
    (c : Context) (i : Intent) (h : List Record) :
    eval lib s [("输入", input k t c i h)] allow = .ok (.b (keep c h i)) := by
  simp only [allow, wm, now, intent, E.first, E.second, E.n, eval, eval_seen]
  rcases i with ⟨_, _ | _⟩ <;> rfl

theorem formula_exact (lib : Library) (s : Snapshot) (k t : Ty)
    (c : Context) (i : Intent) (h : List Record) :
    eval (formula k t :: lib) s [] (.call (formula k t).key (.lit (input k t c i h))) =
       .ok (.b true) ↔ ¬excluded c h i := by
  rw [eval]
  conv => lhs; lhs; simp only [eval]
  change eval lib s [("输入", input k t c i h)] allow = _ ↔ _
  simp [eval_allow, keep_iff]

/-- 过滤作用于完整原始标签记录，无需调用旧的域函数。求值失败原样上抛。 -/
def filtered (lib : Library) (s : Snapshot) (k t : Ty)
    (c : Context) (h : List Record) : List (Offer α) → Result (List (Offer α))
  | [] => .ok []
  | x :: xs => do
      let .b ok ← eval (formula k t :: lib) s []
        (.call (formula k t).key (.lit (input k t c x.intent h))) | throw "期望布尔"
      let ys ← filtered lib s k t c h xs
      return if ok then x :: ys else ys

theorem filtered_eq (lib : Library) (s : Snapshot) (k t : Ty)
    (c : Context) (h : List Record) (raw : List (Offer α)) :
    filtered lib s k t c h raw = .ok (effective c h raw) := by
  induction raw with
  | nil => rfl
  | cons x xs ih =>
    rw [filtered, ih]
    have he : eval (formula k t :: lib) s []
        (.call (formula k t).key (.lit (input k t c x.intent h))) =
         .ok (.b (keep c h x.intent)) := by
      simp only [eval]
      exact eval_allow lib s k t c x.intent h
    rw [he]
    unfold effective
    rw [List.filter_cons]
    rfl

theorem filtered_exact (lib : Library) (s : Snapshot) (k t : Ty)
    (c : Context) (h : List Record) (raw : List (Offer α)) (x : Offer α) :
    (∃ result, filtered lib s k t c h raw = .ok result ∧ x ∈ result) ↔
      x ∈ raw ∧ ¬excluded c h x.intent := by
  simp [filtered_eq, exact_domain]

end Rule.Retry
