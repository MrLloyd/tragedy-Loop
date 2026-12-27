import HistoryRules.Reads

/-! F。差分的视图敏感读取。已受限的安装后快照不能替换为局面净变化。 -/
namespace HistoryRules.Delta
open Rule Rule.Machine

abbrev Reads := List (View × String)

private def uniqueReads (xs : Reads) := xs.foldr (fun r acc => acc.insert r) ([] : Reads)

private theorem mem_unique {x : View × String} {xs : Reads} : x ∈ uniqueReads xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniqueReads]
  | cons y ys ih =>
    simp only [uniqueReads,List.foldr_cons,List.mem_insert_iff,List.mem_cons] at *
    rw [ih]

def closure (lib : Library) (e : E) : Reads :=
  uniqueReads (e.reads ++ e.links.flatMap fun k =>
    match _h : locate k lib with
    | none => []
    | some (d,ds) => closure ds d.body)
termination_by lib.length
decreasing_by exact locate_lt _h

theorem eval_views {s t : Snapshot} (lib : Library) (e : E) (env : Row)
    (eq : ∀ r ∈ closure lib e, readAt s r.1 r.2 = readAt t r.1 r.2) :
    eval lib s env e = eval lib t env e := by
  apply Frame.expr_eq
  · intro r m
    apply eq r
    rw [closure,mem_unique]
    exact List.mem_append_left _ m
  · intro k m d ds found locals
    apply eval_views ds d.body locals
    intro r hr
    apply eq r
    rw [closure,mem_unique]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨k,m,by rw [found]; exact hr⟩
termination_by lib.length
decreasing_by exact locate_lt found

private def encode : Result V → Sum String V
  | .error msg => .inl msg
  | .ok v => .inr v

private theorem encode_inj {x y} (eq : encode x = encode y) : x = y := by
  cases x <;> cases y <;> simp_all [encode]

private def standard := Casting.expr "F4.差分"
private def fields := closure Round.program.library standard

private def footprint (e : E) :=
  if e = standard then fields else closure Round.program.library e

private def input (s : Snapshot) (e : E) :=
  (footprint e).map fun r => encode (readAt s r.1 r.2)

theorem input_eq {s t : Snapshot} {e : E} (env : Row) (eq : input s e = input t e) :
    eval Round.program.library s env e = eval Round.program.library t env e := by
  apply eval_views
  intro r hr
  have m : r ∈ footprint e := by
    unfold footprint
    split
    next he => rw [he] at hr; exact hr
    next => exact hr
  exact encode_inj (List.map_eq_map_iff.mp eq r m)

structure Saved where
  env : Row
  expr : E
  values : List (Sum String V)
  answer : Result V
  valid : ∀ s : Snapshot, input s expr = values → answer = eval Round.program.library s env expr

private def fits (env : Row) (e : E) (vs : List (Sum String V)) (row : Saved) : Bool :=
  decide (env = row.env) && decide (e = row.expr) && decide (vs = row.values)

abbrev Run := Result V × List Saved × Nat

def get (s : Snapshot) (env : Row) (e : E) (table : List Saved) : Run :=
  let vs := input s e
  match table.find? (fits env e vs) with
  | some row => (row.answer,table,1)
  | none =>
    let v := eval Round.program.library s env e
    let row : Saved := ⟨env,e,vs,v,fun _ eq => input_eq env eq.symm⟩
    (v,row :: table.take 47,0)

theorem get_eq (s : Snapshot) (env : Row) (e : E) (table : List Saved) :
    (get s env e table).1 = eval Round.program.library s env e := by
  unfold get
  dsimp only
  split
  next row he =>
    have good := List.find?_some he
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at good
    rw [good.1.2] at *
    rw [good.1.1]
    exact row.valid s good.2
  next => rfl

def publish (s : Snapshot) (env : Row) (e : E) (table : List Saved) : Run :=
  match e with
  | .bind name rhs body =>
    let a := get s env rhs table
    (a.1 >>= fun v => eval Round.program.library s ((name,v)::env) body, a.2)
  | _ => (eval Round.program.library s env e,table,0)

theorem publish_eq (s : Snapshot) (env : Row) (e : E) (table : List Saved) :
    (publish s env e table).1 = eval Round.program.library s env e := by
  cases e <;> try rfl
  simp only [publish,get_eq,eval.eq_7]

end HistoryRules.Delta
