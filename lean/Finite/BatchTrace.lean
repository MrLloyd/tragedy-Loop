import Finite.BatchCollect

/-! 仅用于证明的计算关系。一个推导可以在表达的多个位置采用不同置换。
    隐式动作、收集、协商过滤、选择回查均在同一个表达语言中。 -/
namespace Rule.SameBatch
open Casting

inductive Trace (plan : Schedule) : Library → Snapshot → Row → E → Result V → Prop where
  | ordinary {lib s env e} : Trace plan lib s env e (eval lib s env e)
  | generate {lib s env name src t term} (distinct : name ≠ "累计." ++ name)
      (free : Independent name term) :
      Trace plan lib s env (collect name src t term) (batch plan lib s env name src t term)
  | unary {lib s env x a op} (inner : Trace plan lib s env x a) :
      Trace plan lib s env (.un op x) (do op.apply (← a))
  | binary {lib s env x a y b op} (left : Trace plan lib s env x a)
      (right : Trace plan lib s env y b) :
      Trace plan lib s env (.bin op x y) (do op.apply (← a) (← b))
  | series {lib s env xs z body r name acc} (source : Trace plan lib s env xs r) :
      Trace plan lib s env (.fold name acc xs z body)
        (r.bind fun items => eval lib s env (.fold name acc (.lit items) z body))
  | localValue {lib s env x body r name} (arg : Trace plan lib s env x r) :
      Trace plan lib s env (.bind name x body)
        (r.bind fun value => eval lib s ((name,value)::env) body)
  | branch {lib s env x y z test} (guard : Trace plan lib s env x test) :
      Trace plan lib s env (.cond x y z)
        (test.bind fun b => eval lib s env (.cond (.lit b) y z))
  | sharing {lib s env x k d ds r} (found : locate k lib = some (d,ds))
      (inner : ∀ a, Trace plan ds s [(d.arg,a)] d.body (r a)) :
      Trace plan lib s env (.call k x) ((eval lib s env x).bind r)

theorem Trace.sound {plan lib s env e y} (h : Trace plan lib s env e y) :
    y = eval lib s env e := by
  induction h with
  | ordinary => rfl
  | generate different free => exact batch_exact _ _ _ _ _ _ different free
  | unary _ ih => rw [ih,eval.eq_4]
  | binary _ _ left right => rw [left,right,eval.eq_5]
  | @series lib s env xs z body r name acc _ ih =>
    rw [ih]
    conv => rhs; rw [eval.eq_8]
    cases eval lib s env xs with
    | error => rfl
    | ok u =>
      change eval lib s env (.fold name acc (.lit u) z body) = _
      rw [eval,eval.eq_1]
      rfl
  | localValue _ ih => rw [ih,eval.eq_7];rfl
  | @branch lib s env x y z test _ ih =>
    rw [ih]
    conv => rhs; rw [eval.eq_6]
    cases eval lib s env x with
    | error => rfl
    | ok u =>
      change eval lib s env (.cond (.lit u) y z) = _
      rw [eval,eval.eq_1]
      rfl
  | @sharing lib s env x k d ds r found _ ih =>
    rw [eval.eq_9,found]
    cases eval lib s env x with
    | error => rfl
    | ok u => exact ih u

theorem confluence {p q lib s env e x y}
    (a : Trace p lib s env e x) (b : Trace q lib s env e y) : x = y :=
  a.sound.trans b.sound.symm

abbrev Reader := Library → Snapshot → Row → E → Result V
def Scheduled (p : Schedule) (f : Reader) :=
  ∀ lib s env e, Trace p lib s env e (f lib s env e)
theorem Scheduled.exact {p f} (h : Scheduled p f) : f = eval :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => (h _ _ _ _).sound

/-- G8 先独立生成每一当事人的候选，此时还没有协商结果。-/
def options (plan : Schedule) (lib : Library) (s : Snapshot) (env : Row) :=
  batch plan lib s env "段号" Event.tracksIndex Event.rowT (.call Event.atStage.key (v "段号"))
theorem options_proof (plan : Schedule) (lib : Library) (s : Snapshot) (env : Row) :
    Trace plan lib s env (collect "段号" Event.tracksIndex Event.rowT
      (.call Event.atStage.key (v "段号"))) (options plan lib s env) :=
  .generate (by decide) (independent_call _ _)

def distributed (plan : Schedule) (lib : Library) (s : Snapshot) (env : Row) :=
  (options plan lib s env).bind fun factors =>
    eval lib s env (Joint.product Event.impactT (.lit factors))
def screened (plan : Schedule) (lib : Library) (s : Snapshot) (env : Row) :=
  let chosen := Joint.payloads Event.impactT (v "组合")
  (distributed plan lib s env).bind fun rows =>
    eval lib s env (keep "组合" (.lit rows) Event.rowT (.call "G2.相容" (Event.allMoves chosen)))

theorem table_proof (plan : Schedule) (lib : Library) (s : Snapshot) (env : Row) :
    Trace plan lib s env Event.table.body (screened plan lib s env) := by
  unfold screened distributed
  exact .series (.series (options_proof _ _ _ _))

theorem table_exact (plan : Schedule) (lib : Library) (s : Snapshot) (env : Row) :
    screened plan lib s env = eval lib s env Event.table.body :=
  (table_proof plan lib s env).sound

end Rule.SameBatch
