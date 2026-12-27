import Calculus.Check

namespace Rule

def visibleRow (σ : Schema) (p : Nat) (w : View) (r : Row) : Row :=
  r.filter fun kv => (grant σ p w kv.1).isSome

def restrict (σ : Schema) (p : Nat) (s : Snapshot) : Snapshot :=
  ⟨visibleRow σ p .now s.now, visibleRow σ p .frozen s.frozen,
   s.past.map (visibleRow σ p .past),
   (σ.filter fun f => (grant σ p .past f.name).isSome).map fun f => (f.name,f.ty)⟩

theorem read_scope {σ p w r name v} (h : (name,v) ∈ visibleRow σ p w r) :
    (grant σ p w name).isSome ∧ (name,v) ∈ r := by
  exact ⟨(List.mem_filter.mp h).2,(List.mem_filter.mp h).1⟩

theorem hide {σ : Schema} {p : Nat} {w : View} {k : String} (r : Row) (v : V)
    (h : grant σ p w k = none) :
    visibleRow σ p w ((k,v)::r) = visibleRow σ p w r := by simp [visibleRow,h]

def query (σ : Schema) (p : Nat) (lib : Library) (s : Snapshot) (k : String) (arg : V) : Result V := do
  check σ p lib
  let (d,ds) ← need ("无根 " ++ k) (locate k lib)
  if !arg.valid || arg.ty != d.input then throw (k ++ " 输入值")
  let x ← eval ds (restrict σ p s) [(d.arg,arg)] d.body
  if !x.valid || x.ty != d.output then throw (k ++ " 结果值")
  return x

theorem read_frame {σ p lib s t k arg} (h : restrict σ p s = restrict σ p t) :
    query σ p lib s k arg = query σ p lib t k arg := by simp only [query,h]

def overwrite (r : Row) (k : String) (v : V) : Row := (k,v)::r.filter (·.1 != k)

def put (σ : Schema) (p : Nat) (s : Snapshot) (k : String) (v : V) : Result Snapshot :=
  if allow σ p k = some v.ty ∧ v.valid = true then
    .ok {s with now := overwrite s.now k v}
  else .error ("越权写入或值错误 " ++ k)

theorem overwrite_other (r : Row) (k i : String) (v : V) (hne : i ≠ k) :
    (overwrite r k v).lookup i = r.lookup i := by
  have ne : (i == k) = false := by simp [hne]
  simp only [overwrite, List.lookup_cons, ne]
  induction r with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨j,u⟩
    by_cases hj : j = k
    · subst j; simp [List.lookup_cons,ne,ih]
    · simp [hj,List.lookup_cons,ih]

theorem put_scope {σ p s k v t} (h : put σ p s k v = .ok t) :
    allow σ p k = some v.ty ∧ v.valid = true ∧ t.now.lookup k = some v ∧
    t.frozen = s.frozen ∧ t.past = s.past ∧ t.pastTy = s.pastTy ∧
    ∀ i, i ≠ k → t.now.lookup i = s.now.lookup i := by
  unfold put at h
  split at h
  · rename_i ok
    cases h
    exact ⟨ok.1,ok.2,by simp [overwrite],rfl,rfl,rfl,fun i hi => overwrite_other _ k i v hi⟩
  · contradiction

/-- 同批先求全部值，写入时禁用重复键。相同赋值须先按规则合并。 -/
def install (σ : Schema) (p : Nat) (s : Snapshot) : Row → Result Snapshot
  | [] => .ok s
  | (k,v)::xs =>
    if k ∈ xs.map Prod.fst then .error ("重复写 " ++ k)
    else match put σ p s k v with
      | .ok u => install σ p u xs
      | .error e => .error e

theorem install_frame {σ p s xs t} (h : install σ p s xs = .ok t) :
    t.frozen = s.frozen ∧ t.past = s.past ∧
    ∀ i, (i ∉ xs.map Prod.fst ∨ allow σ p i = none) → t.now.lookup i = s.now.lookup i := by
  induction xs generalizing s with
  | nil => cases h; simp
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    by_cases hk : k ∈ xs.map Prod.fst
    · simp [install,hk] at h
    cases hp : put σ p s k v with
    | error e => simp [install,hk,hp] at h
    | ok u =>
      simp [install,hk,hp] at h
      obtain ⟨a,_,_,b,c,_,d⟩ := put_scope hp
      obtain ⟨e,f,g⟩ := ih h
      refine ⟨e.trans b,f.trans c,?_⟩
      intro i hi
      simp only [List.map_cons,List.mem_cons,not_or] at hi
      have ne : i ≠ k := by intro eq; subst i; simp [a] at hi
      exact (g i (hi.imp_left And.right)).trans (d i ne)

end Rule
