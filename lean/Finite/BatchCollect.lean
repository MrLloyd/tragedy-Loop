import Finite.BatchOrder

/-! 收集各项独立候选的次序可置换。求值错误也须相同，后缀不能看见
    正在构造的参数，且当前因子不能读取其它来源的中间值。 -/
namespace Rule.SameBatch
open Casting Death

def Independent (name : String) (term : E) :=
  ∀ (lib : Library) (s : Snapshot) (env : Row) (x pre : V),
    eval lib s ((name,x)::("累计." ++ name,pre)::env) term = eval lib s ((name,x)::env) term
def launch (lib : Library) (s : Snapshot) (env : Row) (name : String) (term : E) (x : V) :=
  eval lib s ((name,x)::env) term
def gatheredValues (t : Ty) (pre : List V) (items : List (Result V)) : Result V := do
  let ys ← items.mapM id
  return .many .seq t (pre ++ ys)

theorem collect_rows {lib : Library} {s : Snapshot} {env : Row}
    {name : String} (t : Ty) {term : E}
    (different : name ≠ "累计." ++ name) (free : Independent name term)
    (xs pre : List V) :
    xs.foldlM (fun r u => eval lib s ((name,u)::("累计." ++ name,r)::env)
      ((acc name).cat (.one .seq term))) (.many .seq t pre) =
    gatheredValues t pre (xs.map (launch lib s env name term)) := by
  induction xs generalizing pre with
  | nil => simp [gatheredValues]
  | cons x xs ih =>
    have hv : eval lib s ((name,x)::("累计." ++ name,.many .seq t pre)::env)
        (acc name) = .ok (.many .seq t pre) := by
      have d : ("累计." ++ name == name) = false := by simp [Ne.symm different]
      simp [acc,v,eval,List.lookup,d,need]
    have he : eval lib s ((name,x)::("累计." ++ name,.many .seq t pre)::env)
        ((acc name).cat (.one .seq term)) =
        (launch lib s env name term x).map (fun y => V.many .seq t (pre ++ [y])) := by
      rw [E.cat,eval,hv,E.one,eval,free,launch]
      cases eval lib s ((name,x)::env) term <;> rfl
    rw [List.foldlM_cons,he,List.map_cons]
    cases launch lib s env name term x with
    | error e => simp [gatheredValues,Except.map,List.mapM_cons]; rfl
    | ok y =>
      change xs.foldlM _ (V.many .seq t (pre ++ [y])) = _
      rw [ih]
      simp only [gatheredValues,List.mapM_cons,id,Bind.bind,Except.bind,Pure.pure,Except.pure]
      cases (xs.map (launch lib s env name term)).mapM id <;> simp

abbrev Schedule := (n : Nat) → Order n
def batch (schedule : Schedule) (lib : Library) (s : Snapshot) (env : Row)
    (name : String) (src : E) (t : Ty) (term : E) : Result V := do
  let .many .seq _ xs ← eval lib s env src | throw "折叠需要序列"
  gatheredValues t [] (jobs (launch lib s env name term) xs (schedule xs.length))

theorem batch_exact (schedule : Schedule) (lib : Library) (s : Snapshot) (env : Row)
    {name : String} (src : E) (t : Ty) {term : E}
    (different : name ≠ "累计." ++ name) (free : Independent name term) :
    batch schedule lib s env name src t term =
    eval lib s env (collect name src t term) := by
  unfold batch collect flat
  rw [eval]
  cases eval lib s env src with
  | error => rfl
  | ok u =>
    cases u <;> try rfl
    case many k ty xs =>
      cases k <;> try rfl
      rw [E.empty,eval]
      simp only [jobs_exact]
      exact (collect_rows t different free xs []).symm

theorem independent_call (key name : String) : Independent name (.call key (.var name)) := by
  intro lib s env x pre
  rw [eval,eval,eval,eval]
  simp [List.lookup]

end Rule.SameBatch
