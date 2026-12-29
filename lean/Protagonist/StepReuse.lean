import Protagonist.History
import Std.Data.DHashMap

namespace Joint.StepReuse
open Rule Machine

/-- 同一授权链的稳定部分。查询版本与计划实例另记在票上。 -/
structure Owner where
  session : Nat
  rules : Nat
  representation : Nat
  evaluator : Nat
  audience : String
  seats : List String
  deriving DecidableEq

-- 内部全称规格允许任意 Query，但不签发许可。真实受理只用 Plan。
structure Scope (o : Owner) (verified : Bool) where
  instanceId : Nat
  version : Nat
  query : Query
  permission : Bool
  authorized : if verified then seatsFor o.audience permission = .ok o.seats else permission = false
  audience : query.audience = o.audience
  seats : query.target.map View.seat = o.seats

abbrev Plan (o : Owner) := Scope o true

inductive Source where
  | hint | structured | raw | prior
  deriving DecidableEq

structure Frame where
  site : String
  index : Nat
  occurrence : Nat
  slot : Nat
  deriving DecidableEq

structure Address where
  source : Source
  position : Nat -- turn 或本计划 prior 绝对序号
  path : List Frame
  deriving DecidableEq

inductive Key where
  | norm (w : String) (s : State)
  | exec (w : String) (s : State) (n : Normal) (l : Label)
  deriving DecidableEq

-- 仅用于分桶。模式、集合种类和类型仍由完整键逐字段判等。
mutual
  private def valueBucket : V → UInt64
    | .n x => mixHash 0 (hash x)
    | .b x => mixHash 1 (hash x)
    | .key sort x => mixHash (mixHash 2 (hash sort)) (hash x)
    | .pair x y => mixHash (mixHash 3 (valueBucket x)) (valueBucket y)
    | .many _ _ xs => mixHash 4 (valuesBucket xs 0)
    | .null _ => 5
    | .just x => mixHash 6 (valueBucket x)

  private def valuesBucket : List V → UInt64 → UInt64
    | [], acc => acc
    | x :: xs, acc => valuesBucket xs (mixHash acc (valueBucket x))
end

private def logBucket (s : State) : UInt64 :=
  s.log.foldl (fun acc e => mixHash acc (valuesBucket e.label.values 0)) 0

instance : Hashable Key where
  hash
    | .norm w s => hash ((0 : Nat), w, s.log.length, logBucket s)
    | .exec w s n l => hash ((1 : Nat), w, s.log.length, logBucket s,
        n.node.point, valuesBucket l.values 0)

def Output : Key → Type
  | .norm .. => Result (Option Normal)
  | .exec .. => Result State

def original : (k : Key) → Output k
  | .norm _ s => normalize Round.program s
  | .exec _ s n l => execute Round.program s n l

structure Cell (o : Owner) (k : Key) where
  value : Output k
  valid : value = original k

abbrev Table (o : Owner) := Std.DHashMap Key (Cell o)

variable {o : Owner} {b : Bool} {p : Scope o b}

structure Ticket {b : Bool} (p : Scope o b) (k : Key) where
  address : Address
  answer : Cell o k
  miss : Bool

structure Trial {b : Bool} (p : Scope o b) where
  base : Table o
  delta : Table o := {}
  newest : List ((k : Key) × Ticket p k) := []

def lookup (t : Trial p) (k : Key) : Option (Cell o k) :=
  match t.delta.get? k with
  | some v => some v
  | none => t.base.get? k

namespace Suffix

structure Choice where
  whole : Bool
  used : Bool
  row : Row

-- none 单独表示异长。保留两侧原节点，回升时只在右边全等时比较。
def select : Row → Row → Option Choice
  | [], [] => some ⟨true,false,[]⟩
  | old@(a :: xs), fresh@(b :: ys) =>
    match select xs ys with
    | none => none
    | some r =>
      if r.whole && decide (a = b) then some ⟨true,true,old⟩
      else some ⟨false,r.used,if r.used then b :: r.row else fresh⟩
  | _, _ => none

theorem mismatch (x y : Row) : select x y = none ↔ x.length ≠ y.length := by
  induction x generalizing y with
  | nil => cases y <;> simp [select]
  | cons a xs ih =>
    cases y with
    | nil => simp [select]
    | cons b ys =>
      rw [select]
      specialize ih ys
      cases h : select xs ys <;> simp [h] at ih ⊢
      · exact ih
      · split <;> simp [ih]

-- d 是最早可切位置，故旧尾长度为 N-d。该见证只在证明中出现。
structure Cut (x y : Row) (r : Choice) (d : Nat) : Prop where
  bound : d ≤ y.length
  tail : x.drop d = y.drop d
  least : ∀ i, x.drop i = y.drop i → d ≤ i
  whole : r.whole = true ↔ x = y
  used : r.used = true ↔ d < y.length
  origin : r.row = if r.used then y.take d ++ x.drop d else y

theorem longest (x y : Row) (r : Choice) (h : select x y = some r) :
    ∃ d, Cut x y r d := by
  induction x generalizing y r with
  | nil =>
    cases y <;> simp [select] at h
    subst r
    exact ⟨0, by constructor <;> simp⟩
  | cons a xs ih =>
    cases y with
    | nil => simp [select] at h
    | cons b ys =>
      rw [select] at h
      cases e : select xs ys with
      | none => simp [e] at h
      | some u =>
        obtain ⟨d,c⟩ := ih ys u e
        simp only [e, Bool.and_eq_true, decide_eq_true_eq, c.whole] at h
        split at h
        · next eq =>
            obtain ⟨rfl,rfl⟩ := eq
            cases h
            exact ⟨0, by constructor <;> simp⟩
        · next ne =>
            cases h
            have diff : a :: xs ≠ b :: ys := by
              intro eq
              exact ne ⟨(List.cons.inj eq).2,(List.cons.inj eq).1⟩
            refine ⟨d+1, Nat.succ_le_succ c.bound, c.tail, ?_, ?_, ?_, ?_⟩
            · intro i hi
              cases i with
              | zero => exact False.elim (diff hi)
              | succ j => exact Nat.succ_le_succ (c.least j hi)
            · simp [diff]
            · simpa using c.used
            · simp only [c.origin]
              cases u.used <;> simp

theorem value (x y : Row) (r : Choice) (h : select x y = some r) : r.row = y := by
  obtain ⟨_,c⟩ := longest x y r h
  rw [c.origin,c.tail]
  simp

private theorem fromBind {α β : Type} {v : Result α} {f : α → Result β} {b : β}
    (h : (v >>= f) = .ok b) : ∃ a, f a = .ok b := by
  cases v with
  | error => cases h
  | ok a => exact ⟨a,h⟩

theorem shape (p : Program) (s : State) (n : Normal) (l : Label) (t : State)
    (h : execute p s n l = .ok t) :
    ∃ ms, t.log = s.log ++ [⟨l,ms,t.now,t.pc⟩] := by
  unfold execute at h
  repeat obtain ⟨_,h⟩ := fromBind h
  cases h
  exact ⟨_,rfl⟩

def rebuild (s t : State) : State :=
  match select s.now t.now with
  | some ⟨_,true,row⟩ =>
    match t.log.getLast? with
    | some e => ⟨row,t.pc,s.log ++ [{e with after := row}]⟩
    | none => t
  | _ => t

theorem rebuild_eq (p : Program) (s : State) (n : Normal) (l : Label) (t : State)
    (h : execute p s n l = .ok t) : rebuild s t = t := by
  obtain ⟨ms,log⟩ := shape p s n l t h
  unfold rebuild
  split
  · next w row eq =>
      have same : row = t.now := value _ _ _ eq
      rw [same,log]
      simp only [List.getLast?_concat]
      rw [← log]
  · rfl

end Suffix

def adapt : (k : Key) → Output k → Output k
  | .norm .., v => v
  | .exec _ s _ _, v =>
    match v with
    | .error _ => v
    | .ok t => .ok (Suffix.rebuild s t)

theorem adapt_eq (k : Key) : adapt k (original k) = original k := by
  cases k with
  | norm => rfl
  | exec w s n l =>
    simp only [original, adapt]
    cases h : execute Round.program s n l with
    | error => rfl
    | ok t => simp [Suffix.rebuild_eq _ _ _ _ _ h]

@[inline] def missCell (k : Key) : Cell o k :=
  ⟨adapt k (original k),adapt_eq k⟩

theorem missCell_eq (k : Key) : missCell (o := o) k = ⟨original k,rfl⟩ := by
  simp [missCell,adapt_eq]

def request (t : Trial p) (a : Address) (k : Key) : Ticket p k × Trial p :=
  match lookup t k with
  | some v =>
    let r : Ticket p k := ⟨a,v,false⟩
    (r, {t with newest := ⟨k,r⟩ :: t.newest})
  | none =>
    let v : Cell o k := missCell k
    let r : Ticket p k := ⟨a,v,true⟩
    (r, {t with delta := t.delta.insert k v, newest := ⟨k,r⟩ :: t.newest})

theorem request_eq (t : Trial p) (a : Address) (k : Key) :
    request t a k = (
  match lookup t k with
  | some v =>
    let r : Ticket p k := ⟨a,v,false⟩
    (r, {t with newest := ⟨k,r⟩ :: t.newest})
  | none =>
    let v : Cell o k := ⟨original k,rfl⟩
    let r : Ticket p k := ⟨a,v,true⟩
    (r, {t with delta := t.delta.insert k v, newest := ⟨k,r⟩ :: t.newest})) := by
  unfold request
  simp only [missCell_eq]

def merge (b : Table o) (xs : List ((k : Key) × Cell o k)) : Table o :=
  xs.foldl (fun m e => m.insert e.1 e.2) b

def commit (t : Trial p) := merge t.base t.delta.toList
def discard (t : Trial p) := t.base

variable (t : Trial p) (a : Address) (k j : Key)

section
variable {p : Plan o} (t : Trial p) (a : Address) (k j : Key)
theorem exact_result : (request t a k).1.answer.value = original k :=
  (request t a k).1.answer.valid

theorem hit (v : Cell o k) (h : lookup t k = some v) :
    (request t a k).1 = ⟨a,v,false⟩ ∧ (request t a k).2.delta = t.delta := by
  simp [request,h]

theorem write (h : lookup t k = none) :
    (request t a k).1.miss = true ∧
    (request t a k).2.delta.get? k = some (request t a k).1.answer := by
  simp [request,h]

theorem trace :
    (request t a k).1.address = a ∧
    (request t a k).2.newest = ⟨k,(request t a k).1⟩ :: t.newest ∧
    discard (request t a k).2 = discard t := by
  unfold request
  split <;> exact ⟨rfl,rfl,rfl⟩

end

theorem afterScope :
    lookup (request t a k).2 j =
      if h : k = j then some (h ▸ (request t a k).1.answer) else lookup t j := by
  by_cases e : k = j
  · subst j
    cases h : lookup t k with
    | none =>
      simp only [request,h]
      simp [lookup]
    | some v =>
      simp only [request,h]
      simpa [lookup] using h
  · simp only [dif_neg e]
    unfold request
    split
    · rfl
    · simp [lookup,Std.DHashMap.get?_insert,e]



private theorem uniqueCell (x y : Cell o k) : x = y := by
  cases x; cases y
  simp_all

private theorem merge_some (xs : List ((i : Key) × Cell o i)) (b : Table o) (v : Cell o k) :
    (merge b xs).get? k = some v ↔ ⟨k,v⟩ ∈ xs ∨ b.get? k = some v := by
  induction xs generalizing b with
  | nil => simp [merge]
  | cons e xs ih =>
    obtain ⟨i,u⟩ := e
    change (merge (b.insert i u) xs).get? k = some v ↔ _
    rw [ih,List.mem_cons]
    by_cases eq : i = k
    · subst i
      rw [uniqueCell k u v]
      simp
    · have ne : (⟨k,v⟩ : (i : Key) × Cell o i) ≠ ⟨i,u⟩ :=
        fun h => eq (congrArg Sigma.fst h).symm
      simp [ne,Std.DHashMap.get?_insert,eq]

theorem committedScope : (commit t).get? k = lookup t k := by
  have eq (v : Cell o k) : (commit t).get? k = some v ↔
      t.delta.get? k = some v ∨ t.base.get? k = some v := by
    rw [commit,merge_some,Std.DHashMap.mem_toList_iff_get?_eq_some]
  unfold lookup
  cases d : t.delta.get? k with
  | some v => exact (eq v).mpr (.inl d)
  | none =>
    cases b : t.base.get? k with
    | some v => exact (eq v).mpr (.inr b)
    | none =>
      cases c : (commit t).get? k with
      | none => rfl
      | some v => simp [d,b] at eq; exact absurd c (eq v)

def resume (q : Scope o b) : Trial q := {base := commit t}

theorem resumedScope (q : Scope o b) : lookup (resume t q) k = lookup t k := by
  simp [lookup,resume,committedScope]

/-- 一条成功链，跨请求只能同所有者提交。计数来自实际请求的未中标记。 -/
inductive Chain {o : Owner} (key : Key) :
    {b : Bool} → {p : Scope o b} → Trial p → Nat → {q : Scope o b} → Trial q → Prop where
  | stop {b} {p : Scope o b} (t : Trial p) : Chain key t 0 t
  | call {b} {p q : Scope o b} (t : Trial p) (a : Address) (j : Key) {n} {u : Trial q} :
      Chain key (request t a j).2 n u →
      Chain key t ((if j = key ∧ (request t a j).1.miss then 1 else 0) + n) u
  | next {b} {p q r : Scope o b} (t : Trial p) {n} {u : Trial r} :
      Chain key (resume t q) n u → Chain key t n u

theorem onceScope {q : Scope o b} {u : Trial q} {n : Nat} (h : Chain k t n u) :
    n ≤ (if (lookup t k).isSome then 0 else 1) := by
  induction h with
  | stop => exact Nat.zero_le _
  | next t h ih => simpa [resumedScope] using ih
  | call t a j h ih =>
    rw [afterScope] at ih
    by_cases e : j = k
    · subst j
      simp at ih
      cases l : lookup t k <;> simp [request,l,ih]
    · simpa [e] using ih




variable {p : Plan o} (t : Trial p) (a : Address) (k j : Key)

theorem committed : (commit t).get? k = lookup t k := committedScope t k

theorem resumed (q : Plan o) : lookup (resume t q) k = lookup t k := resumedScope t k q

theorem after :
    lookup (request t a k).2 j =
      if h : k = j then some (h ▸ (request t a k).1.answer) else lookup t j :=
  afterScope t a k j

theorem once {q : Plan o} {u : Trial q} {n : Nat} (h : Chain k t n u) :
    n ≤ (if (lookup t k).isSome then 0 else 1) := onceScope t k h

variable (w : String) (s : State) (n : Normal) (l : Label)

def normValue : Result (Option Normal) :=
  (request t a (.norm w s)).1.answer.value

def execValue : Result State :=
  (request t a (.exec w s n l)).1.answer.value

theorem norm_eq : normValue t a w s = normalize Round.program s :=
  exact_result t a (.norm w s)

theorem exec_eq : execValue t a w s n l = execute Round.program s n l :=
  exact_result t a (.exec w s n l)

theorem edge_eq (visit : State → Report) :
    (match execValue t a w s n l with
     | .error _ => ({failed := true} : Report)
     | .ok u => explored n.node.point (visit u)) = edge s n visit l := by
  rw [exec_eq]; rfl

theorem follow_eq (visit : State → Forest) :
    (match execValue t a w s n l with
     | .error _ => ({failed := true} : Forest)
     | .ok u => let r := visit u; {r with steps := r.steps + 1}) =
      Forest.follow s n visit l := by
  rw [exec_eq]; rfl

theorem children_eq (fast : Bool) (h : Target) (visit : State → Forest) :
    (match normValue t a w s with
     | .error _ => ({failed := true} : Forest)
     | .ok none => {}
     | .ok (some m) => Forest.collect (Forest.follow s m visit) (Forest.labels fast h s m)) =
      Forest.children fast h s visit := by
  rw [norm_eq]; rfl

theorem search_eq (opts : Switches) (h : Target) (d : Nat)
    (notHit : exactView h s = false) (go : (checkNow opts s && !fits h s) = false) :
    (match normValue t a w s with
     | .error _ => ({failed := true} : Report)
     | .ok none => {}
     | .ok (some m) =>
       firstHit (edge s m (fun u => search opts h u d)) (nextRows opts h s m)) =
      search opts h s (d+1) := by
  rw [norm_eq,search]
  simp only [notHit,go,Bool.false_eq_true,if_false]
  rfl

end Joint.StepReuse

