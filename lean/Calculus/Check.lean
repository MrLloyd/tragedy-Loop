import Calculus.Eval
namespace Rule

def grant (schema : Schema) (p : Nat) (w : View) (f : String) : Option Ty := do
  let r ← schema.find? (·.name == f)
  guard (r.read.contains (p,w))
  return if w == .past then .many .seq r.ty else r.ty

def allow (schema : Schema) (p : Nat) (f : String) : Option Ty := do
  let r ← schema.find? (·.name == f)
  guard (r.write.contains p)
  return r.ty

def infer (schema : Schema) (p : Nat) (lib : Library) (env : Layout)
    (path : String) (e : E) : Result Ty := do
  match e with
  | .lit v =>
    if !v.valid then throw (path ++ " 非规范字面量")
    return v.ty
  | .var name => need (path ++ " 未绑定 " ++ name) (env.lookup name)
  | .field w f => need (path ++ " 越权读 " ++ f) (grant schema p w f)
  | .un op x =>
    let a ← infer schema p lib env (path ++ ".0") x
    need (path ++ " 一元类型 " ++ reprStr op) (op.check a)
  | .bin op x y =>
    let a ← infer schema p lib env (path ++ ".0") x
    let b ← infer schema p lib env (path ++ ".1") y
    need (path ++ " 二元类型 " ++ reprStr op) (op.check a b)
  | .cond t x y =>
    let c ← infer schema p lib env (path ++ ".0") t
    let a ← infer schema p lib env (path ++ ".1") x
    let b ← infer schema p lib env (path ++ ".2") y
    if c != .bit || a != b then throw (path ++ " 分支类型")
    return a
  | .bind name x body =>
    let t ← infer schema p lib env (path ++ ".0") x
    infer schema p lib ((name,t)::env) (path ++ ".1") body
  | .fold item acc xs z body =>
    let .many .seq t ← infer schema p lib env (path ++ ".0") xs
      | throw (path ++ " 折叠需要序列")
    let a ← infer schema p lib env (path ++ ".1") z
    let b ← infer schema p lib ((item,t)::(acc,a)::env) (path ++ ".2") body
    if item == acc || a != b then throw (path ++ " 折叠绑定")
    return a
  | .call k x =>
    let (d,_) ← need (path ++ " 悬空或递归引用 " ++ k) (locate k lib)
    let a ← infer schema p lib env (path ++ ".0") x
    if a != d.input then throw (path ++ " 错绑 " ++ k)
    return d.output

def E.links : E → List String
  | .lit _ | .var _ | .field .. => []
  | .un _ x => x.links
  | .bin _ x y | .bind _ x y => x.links ++ y.links
  | .cond t x y | .fold _ _ t x y => t.links ++ x.links ++ y.links
  | .call k x => k :: x.links

def E.reads : E → List (View × String)
  | .lit _ | .var _ => []
  | .field w f => [(w,f)]
  | .un _ x => x.reads
  | .bin _ x y | .bind _ x y => x.reads ++ y.reads
  | .cond t x y | .fold _ _ t x y => t.reads ++ x.reads ++ y.reads
  | .call _ x => x.reads

/-- 独立复核直接依赖与权限，给出每一行的归纳证书。 -/
structure Scoped (σ : Schema) (p : Nat) (lib : Library) (d : Formula) : Prop where
  fresh : d.key ∉ lib.map Formula.key
  typed : infer σ p lib [(d.arg,d.input)] d.key d.body = .ok d.output
  earlier : ∀ k ∈ d.body.links, ∃ f tail, locate k lib = some (f,tail) ∧ tail.length < lib.length
  readable : ∀ r ∈ d.body.reads, (grant σ p r.1 r.2).isSome = true

inductive Closed (σ : Schema) (p : Nat) : Library → Prop
  | nil : Closed σ p []
  | add {lib d} : Closed σ p lib → Scoped σ p lib d → Closed σ p (d::lib)

def checkOne (σ : Schema) (p : Nat) (lib : Library) (d : Formula) : Result Unit :=
  match infer σ p lib [(d.arg,d.input)] d.key d.body with
  | .error e => .error e
  | .ok t =>
    if t ≠ d.output then .error (d.key ++ " 返回类型")
    else if d.key ∈ lib.map Formula.key then .error (d.key ++ " 重复键")
    else if d.body.links.all (fun k => (locate k lib).isSome) &&
      d.body.reads.all (fun r => (grant σ p r.1 r.2).isSome)
    then .ok () else .error (d.key ++ " 依赖越界")

theorem checkOne_sound {σ p lib d} (h : checkOne σ p lib d = .ok ()) :
    Scoped σ p lib d := by
  unfold checkOne at h
  split at h
  · contradiction
  rename_i t ht
  split at h
  · contradiction
  rename_i he
  split at h
  · contradiction
  rename_i hn
  split at h
  · rename_i checks
    simp only [Bool.and_eq_true, List.all_eq_true] at checks
    refine ⟨hn, by rw [ht, Decidable.byContradiction he], ?_, checks.2⟩
    intro k hk
    have hsome := checks.1 k hk
    cases hl : locate k lib with
    | none => simp [hl] at hsome
    | some a => exact ⟨a.1,a.2,rfl,locate_lt hl⟩
  · contradiction

def check (σ : Schema) (p : Nat) : Library → Result Unit
  | [] => .ok ()
  | d::ds =>
    match check σ p ds with
    | .error e => .error e
    | .ok _ => checkOne σ p ds d

theorem check_sound {σ p lib} (h : check σ p lib = .ok ()) : Closed σ p lib := by
  induction lib with
  | nil => exact .nil
  | cons d ds ih =>
    simp only [check] at h
    split at h
    · contradiction
    · exact .add (ih (by assumption)) (checkOne_sound h)

theorem distinct {σ p lib} (h : Closed σ p lib) : (lib.map Formula.key).Nodup := by
  induction h with
  | nil => simp
  | add _ hd ih => exact List.nodup_cons.mpr ⟨hd.fresh, ih⟩

end Rule
