import Protagonist.StepReuse

namespace Joint.StepReuse.Traversal
open Rule Machine
variable {o : Owner} {b : Bool} {p : Scope o b} {α β : Type}

/-- 只允许串接本计划的真实请求，不在页内提交。 -/
inductive Calls : Trial p → Trial p → Prop where
  | nil (t) : Calls t t
  | one (t : Trial p) (a : Address) (k : Key) : Calls t (request t a k).2
  | seq {t u v : Trial p} : Calls t u → Calls u v → Calls t v

theorem Calls.extendScope {t u : Trial p} (h : Calls t u) (k : Key)
    {q : Scope o b} {v : Trial q} {m} (tail : Chain k u m v) :
    ∃ n, Chain k t n v := by
  induction h generalizing m with
  | nil => exact ⟨_,tail⟩
  | one t a j => exact ⟨_,.call t a j tail⟩
  | seq _ _ left right =>
    obtain ⟨_,e⟩ := right tail
    exact left e

structure OutputPair {b : Bool} (p : Scope o b) (α : Type) where
  value : α
  trial : Trial p

-- 规格只在子类型谓词中出现，投影无需传递可计算的原搜索值。
abbrev Run (t : Trial p) (spec : α) :=
  { r : OutputPair p α // r.value = spec ∧ Calls t r.trial }

theorem boundedScope {t : Trial p} {x : α} (r : Run t x) (k : Key) :
    ∃ n, Chain k t n r.val.trial ∧ n ≤ (if (lookup t k).isSome then 0 else 1) := by
  obtain ⟨n,h⟩ := r.property.2.extendScope k (.stop _)
  exact ⟨n,h,onceScope t k h⟩

def done (t : Trial p) (x : α) : Run t x := ⟨⟨x,t⟩,rfl,.nil t⟩

@[inline] def bind {t : Trial p} (x : Unit → α) (r : Run t (x ())) (f : α → β)
    (g : ∀ y, (u : Trial p) → Run u (f y)) : Run t (f (x ())) :=
  let b := g r.val.value r.val.trial
  ⟨⟨b.val.value,b.val.trial⟩,b.property.1.trans (congrArg f r.property.1),.seq r.property.2 b.property.2⟩

@[inline] def map {t : Trial p} (x : Unit → α) (r : Run t (x ())) (f : α → β) : Run t (f (x ())) :=
  ⟨⟨f r.val.value,r.val.trial⟩,congrArg f r.property.1,r.property.2⟩

def ask (t : Trial p) (a : Address) (k : Key) : Run t (original k) :=
  let r := request t a k
  ⟨⟨r.1.answer.value,r.2⟩,r.1.answer.valid,.one t a k⟩

def atSlot (a : Address) (site : String) (i occ slot : Nat) : Address :=
  {a with path := a.path ++ [⟨site,i,occ,slot⟩]}

def first (f : Label → Report)
    (visit : ∀ l, Address → (u : Trial p) → Run u (f l))
    (a : Address) (i : Nat) (t : Trial p) (ls : List Label) :
    Run t (firstHit f ls) :=
  match ls with
  | [] => done t ({} : Report)
  | l :: rest =>
    bind (fun _ => f l) (visit l (atSlot a "edge" i i i) t)
      (fun r => if r.hit.isSome then r else
        let b := firstHit f rest
        {b with counts := r.counts.plus b.counts, failed := r.failed || b.failed})
      fun r u =>
        if h : r.hit.isSome then by simp only [if_pos h]; exact done u r
        else by
          simp only [if_neg h]
          exact map (fun _ => firstHit f rest) (first f visit a (i+1) u rest) fun b =>
            {b with counts := r.counts.plus b.counts, failed := r.failed || b.failed}

-- 先求右尾。i 是原下标，rest.length 是访问序，返回仍为左接右。
def allRows (f : Label → Forest)
    (visit : ∀ l, Address → (u : Trial p) → Run u (f l))
    (a : Address) (i : Nat) (t : Trial p) (ls : List Label) :
    Run t (Forest.collect f ls) :=
  match ls with
  | [] => done t ({} : Forest)
  | l :: rest =>
    bind (fun _ => Forest.collect f rest) (allRows f visit a (i+1) t rest) (fun b => (f l).join b)
      fun b u => map (fun _ => f l) (visit l (atSlot a "follow" i rest.length i) u) (·.join b)

def prompt (opts : Switches) (w : String) (s : State) (d : Nat)
    (a : Address) (t : Trial p) : Run t (search opts p.query.target s d) := by
  rw [search.eq_def]
  split
  · exact done t ({hit := some s} : Report)
  split
  · exact done t ({} : Report)
  cases d with
  | zero => exact done t ({} : Report)
  | succ d =>
    refine bind (fun _ => original (.norm w s)) (ask t (atSlot a "search.normalize" 0 0 0) (.norm w s))
      (fun z : Result (Option Normal) => match z with
       | .error _ => ({failed := true} : Report)
       | .ok none => {}
       | .ok (some n) => firstHit (edge s n (fun x => search opts p.query.target x d))
           (nextRows opts p.query.target s n)) ?_
    intro z u
    cases z with
    | error _ => exact done u ({failed := true} : Report)
    | ok n =>
      cases n with
      | none => exact done u ({} : Report)
      | some n =>
        refine first (edge s n (fun x => search opts p.query.target x d)) ?_ a 0 u
          (nextRows opts p.query.target s n)
        intro l b v
        refine bind (fun _ => original (.exec w s n l)) (ask v (atSlot b "edge.execute" 0 0 0) (.exec w s n l))
          (fun z : Result State => match z with
           | .error _ => ({failed := true} : Report)
           | .ok x => explored n.node.point (search opts p.query.target x d)) ?_
        intro z r
        cases z with
        | error _ => exact done r ({failed := true} : Report)
        | ok x => exact map (fun _ => search opts p.query.target x d) (prompt opts w x d (atSlot b "search" 0 0 1) r) (explored n.node.point)

def trees (fast : Bool) (w : String) (s : State) (d : Nat)
    (a : Address) (t : Trial p) : Run t (forest fast p.query.target s d) := by
  cases d with
  | zero => exact done t (Forest.inspect p.query.target s (fun _ => {}))
  | succ d =>
    rw [forest,Forest.inspect]
    split
    · refine map (fun _ => Forest.children fast p.query.target s
        (fun x => forest fast p.query.target x d)) ?_
        (fun b => if exactView p.query.target s then {b with states := s :: b.states} else b)
      refine bind (fun _ => original (.norm w s)) (ask t (atSlot a "children.normalize" 0 0 0) (.norm w s))
        (fun z : Result (Option Normal) => match z with
         | .error _ => ({failed := true} : Forest)
         | .ok none => {}
         | .ok (some n) => Forest.collect
             (Forest.follow s n (fun x => forest fast p.query.target x d))
             (Forest.labels fast p.query.target s n)) ?_
      intro z u
      cases z with
      | error _ => exact done u ({failed := true} : Forest)
      | ok n =>
        cases n with
        | none => exact done u ({} : Forest)
        | some n =>
          refine allRows (Forest.follow s n (fun x => forest fast p.query.target x d))
            ?_ a 0 u (Forest.labels fast p.query.target s n)
          intro l b v
          refine bind (fun _ => original (.exec w s n l)) (ask v (atSlot b "follow.execute" 0 0 0) (.exec w s n l))
            (fun z : Result State => match z with
             | .error _ => ({failed := true} : Forest)
             | .ok x => let y := forest fast p.query.target x d
                        {y with steps := y.steps + 1}) ?_
          intro z r
          cases z with
          | error _ => exact done r ({failed := true} : Forest)
          | ok x => exact map (fun _ => forest fast p.query.target x d) (trees fast w x d (atSlot b "forest" 0 0 1) r) (fun y => {y with steps := y.steps + 1})
    · exact done t ({cuts := 1} : Forest)

/-- 调度方只需给出本计划的绝对位置，旧命中按初始队列编号。 -/
inductive Page where
  | structured (turn : Nat)
  | raw (turn : Nat)
  | prior (absolute : Nat)

def Page.root : Page → Address
  | .structured i => ⟨.structured,i,[]⟩
  | .raw i => ⟨.raw,i,[]⟩
  | .prior i => ⟨.prior,i,[]⟩

def Page.fast : Page → Bool
  | .raw _ => false
  | _ => true

variable (w : String) (s : State) (d : Nat) (t : Trial p)

def hint (turn : Nat) := prompt {} w s d ⟨.hint,turn,[]⟩ t
def full (page : Page) := trees page.fast w s d page.root t

variable {p : Plan o} (t : Trial p)

theorem Calls.extend {t u : Trial p} (h : Calls t u) (k : Key)
    {q : Plan o} {v : Trial q} {m} (tail : Chain k u m v) :
    ∃ n, Chain k t n v := h.extendScope k tail

theorem bounded {t : Trial p} {x : α} (r : Run t x) (k : Key) :
    ∃ n, Chain k t n r.val.trial ∧ n ≤ (if (lookup t k).isSome then 0 else 1) :=
  boundedScope r k

theorem hint_eq (turn : Nat) :
    (hint w s d t turn).val.value = search {} p.query.target s d :=
  (hint w s d t turn).property.1

theorem full_eq (page : Page) :
    (full w s d t page).val.value = forest page.fast p.query.target s d :=
  (full w s d t page).property.1

theorem hint_chain (turn : Nat) (k : Key) :
    ∃ n, Chain k t n (hint w s d t turn).val.trial ∧
      n ≤ (if (lookup t k).isSome then 0 else 1) :=
  bounded (hint w s d t turn) k

theorem full_chain (page : Page) (k : Key) :
    ∃ n, Chain k t n (full w s d t page).val.trial ∧
      n ≤ (if (lookup t k).isSome then 0 else 1) :=
  bounded (full w s d t page) k

end Joint.StepReuse.Traversal
