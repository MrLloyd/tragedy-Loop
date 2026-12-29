import audit.joint.reuse.address.Proof

namespace Joint.StepReuse.Traversal.Compare
open Rule Machine
variable {o : Owner} {b : Bool} {p : Scope o b} {α β : Type}
variable {t u v x y z : Trial p}
set_option maxHeartbeats 400000

def Same (t u : Trial p) := ∀ k, lookup t k = lookup u k

def route (l : List ((k : Key) × Ticket p k)) := l.map fun e => (e.1, e.2.address)

def keys (l : List ((k : Key) × Ticket p k)) := l.map Sigma.fst

def marks (l : List ((k : Key) × Ticket p k)) := l.map fun e => e.2.miss

-- 最终查表逐键比较。未中位列相等恰要求起表在实际访问键上相等。
def Span (t u x y : Trial p) : Prop :=
  ∃ l r, x.newest = l ++ t.newest ∧ y.newest = r ++ u.newest ∧
    route l = route r ∧
    (∀ k, lookup x k = lookup y k ↔ k ∈ keys l ∨ lookup t k = lookup u k) ∧
    (marks l = marks r ↔ ∀ k ∈ keys l, lookup t k = lookup u k) ∧
    (marks l = marks r → l = r)

theorem idle (t u : Trial p) : Span t u t u :=
  ⟨[],[],rfl,rfl,rfl,by simp [keys],by simp [keys],fun _ => rfl⟩

-- newest 头插，后段放在前段左边。路线相等给出可消去的分段长度。
theorem glue (h : Span t u x y) (g : Span x y v z) : Span t u v z := by
  obtain ⟨l,r,hl,hr,e,f,a,b⟩ := h
  obtain ⟨m,n,hm,hn,d,q,c,i⟩ := g
  refine ⟨m ++ l,n ++ r,by rw [hm,hl,List.append_assoc],by rw [hn,hr,List.append_assoc],?_,?_,?_,?_⟩
  · unfold route at *
    rw [List.map_append,List.map_append,d,e]
  · intro k
    rw [q,f]
    simp [keys,or_assoc]
  · have len : (marks m).length = (marks n).length := by
      simpa [route,marks] using congrArg List.length d
    have parts : marks (m ++ l) = marks (n ++ r) ↔ marks m = marks n ∧ marks l = marks r := by
      simp only [marks,List.map_append]
      exact ⟨fun h => List.append_inj h len,fun h => by rw [h.1,h.2]⟩
    rw [parts,c,a]
    have eq : keys (m ++ l) = keys m ++ keys l := List.map_append
    rw [eq]
    constructor
    · rintro ⟨hm,hl⟩ k hk
      rcases List.mem_append.mp hk with j | j
      · exact ((f k).mp (hm k j)).elim (hl k) id
      · exact hl k j
    · intro h
      exact ⟨fun k j => (f k).mpr (.inr (h k (List.mem_append_left _ j))),
        fun k j => h k (List.mem_append_right _ j)⟩
  · intro h
    simp only [marks,List.map_append] at h
    have eq := List.append_inj h (by simpa [route] using congrArg List.length d)
    rw [i eq.1,b eq.2]

def Twin {a : α} (r : Run t a) (s : Run u a) :=
  r.val.value = s.val.value ∧ Span t u r.val.trial s.val.trial

theorem stop (a : α) : Twin (done t a) (done u a) := ⟨rfl,idle ..⟩

theorem single (t u : Trial p) (a : Address) (k : Key) :
    Twin (ask t a k) (ask u a k) := by
  have log (w : Trial p) :
      (request w a k).2.newest = [⟨k,(request w a k).1⟩] ++ w.newest ∧
      (request w a k).1.address = a := by
    unfold request
    split <;> exact ⟨rfl,rfl⟩
  refine ⟨(ask t a k).property.1.trans (ask u a k).property.1.symm,
    _,_,(log t).1,(log u).1,?_,?_,?_,?_⟩
  · simp [route,(log t).2,(log u).2]
  · intro j
    change lookup (request t a k).2 j = lookup (request u a k).2 j ↔ _
    rw [afterScope,afterScope]
    by_cases h : k = j
    · subst j
      have cell (w : Trial p) : (request w a k).1.answer = (⟨original k,rfl⟩ : Cell o k) := by
        generalize (request w a k).1.answer = v
        cases v with
        | mk v hv => subst v; rfl
      simp [keys,cell]
    · simp [keys,h,Ne.symm h]
  · simp only [marks,keys,List.map_cons,List.map_nil,List.cons.injEq,and_true,
      List.mem_singleton,forall_eq]
    unfold request
    cases lookup t k <;> cases lookup u k <;> simp
    rename_i v w
    cases v; cases w; simp_all
  · unfold request
    cases lookup t k <;> cases lookup u k <;> simp [marks]
    rename_i v w
    cases v; cases w; simp_all

theorem chain {a : Unit → α} {r : Run t (a ())} {s : Run u (a ())}
    {f : α → β} {g : ∀ i, (w : Trial p) → Run w (f i)}
    (h : Twin r s) (hg : ∀ i w w', Twin (g i w) (g i w')) :
    Twin (bind a r f g) (bind a s f g) := by
  refine ⟨(bind a r f g).property.1.trans (bind a s f g).property.1.symm,glue h.2 ?_⟩
  change Span _ _ (g r.val.value r.val.trial).val.trial (g s.val.value s.val.trial).val.trial
  rw [h.1]
  exact (hg ..).2

theorem mapped {a : Unit → α} {r : Run t (a ())} {s : Run u (a ())}
    {f : α → β} (h : Twin r s) : Twin (map a r f) (map a s f) :=
  ⟨congrArg f h.1,h.2⟩

theorem castBoth {a c : α} (e : Run t a = Run t c) (d : Run u a = Run u c)
    (r : Run t c) (s : Run u c) (h : a = c) :
    Twin (e.mpr r) (d.mpr s) ↔ Twin r s := by
  subst c
  rfl

theorem leftRows (f : Label → Report)
    (visit : ∀ l, Address → (w : Trial p) → Run w (f l))
    (hv : ∀ l a t u, Twin (visit l a t) (visit l a u))
    (a : Address) (i : Nat) (t u : Trial p) (ls : List Label) :
    Twin (first f visit a i t ls) (first f visit a i u ls) := by
  induction ls generalizing i t u with
  | nil => rw [first,first]; exact stop _
  | cons l ls ih =>
    rw [first,first]
    refine chain (hv ..) ?_
    intro r w w'
    split
    · next h => rw [castBoth _ _ _ _ (if_pos h)]; exact stop _
    · next h => rw [castBoth _ _ _ _ (if_neg h)]; exact mapped (ih ..)

theorem rightRows (f : Label → Forest)
    (visit : ∀ l, Address → (w : Trial p) → Run w (f l))
    (hv : ∀ l a t u, Twin (visit l a t) (visit l a u))
    (a : Address) (i : Nat) (t u : Trial p) (ls : List Label) :
    Twin (allRows f visit a i t ls) (allRows f visit a i u ls) := by
  induction ls generalizing i t u with
  | nil => rw [allRows,allRows]; exact stop _
  | cons l ls ih =>
    rw [allRows,allRows]
    exact chain (ih ..) (fun _ _ _ => mapped (hv ..))

theorem branch {C : Prop} (d : Decidable C) {T U : Type} {F : T → U → Prop}
    {n : ¬ C → T} {y : C → T} {m : ¬ C → U} {z : C → U}
    (hn : ∀ h, F (n h) (m h)) (hy : ∀ h, F (y h) (z h)) :
    F (Decidable.casesOn (motive := fun _ => T) d n y)
      (Decidable.casesOn (motive := fun _ => U) d m z) := by
  cases d with
  | isFalse h => exact hn h
  | isTrue h => exact hy h

theorem promptEq (opts : Switches) (w : String) (s : State) (d : Nat)
    (a : Address) (t u : Trial p) :
    Twin (prompt opts w s d a t) (prompt opts w s d a u) := by
  induction d generalizing s a t u <;>
    rw [prompt.eq_def,prompt.eq_def,castBoth _ _ _ _ (search.eq_def ..)]
  all_goals
    refine branch (F := Twin) _ ?_ ?_
    case refine_2 => intro h; rw [castBoth _ _ _ _ (if_pos h)]; exact stop _
    intro h; rw [castBoth _ _ _ _ (if_neg h)]
    refine branch (F := Twin) _ ?_ ?_
    case refine_2 => intro g; rw [castBoth _ _ _ _ (if_pos g)]; exact stop _
    intro g; rw [castBoth _ _ _ _ (if_neg g)]
  · exact stop _
  · rename_i d ih
    refine chain (single ..) ?_
    intro z w₁ w₂
    cases z with
    | error => exact stop _
    | ok n =>
      cases n with
      | none => exact stop _
      | some n =>
        apply leftRows
        intro l c v₁ v₂
        refine chain (single ..) ?_
        intro z r₁ r₂
        cases z with
        | error => exact stop _
        | ok x => exact mapped (ih x _ r₁ r₂)

theorem treesEq (fast : Bool) (w : String) (s : State) (d : Nat)
    (a : Address) (t u : Trial p) :
    Twin (trees fast w s d a t) (trees fast w s d a u) := by
  induction d generalizing s a t u with
  | zero => rw [trees.eq_def,trees.eq_def]; exact stop _
  | succ d ih =>
    rw [trees.eq_def,trees.eq_def]
    dsimp only [Nat.casesAuxOn]
    refine (castBoth _ _ _ _ ?_).mpr ?_
    · rw [forest]
    refine (castBoth _ _ _ _ ?_).mpr ?_
    · rw [Forest.inspect]
    refine branch (F := Twin) _ ?_ ?_
    · intro h; rw [castBoth _ _ _ _ (if_neg h)]; exact stop _
    intro h; rw [castBoth _ _ _ _ (if_pos h)]
    apply mapped
    refine chain (single ..) ?_
    intro z w₁ w₂
    cases z with
    | error => exact stop _
    | ok n =>
      cases n with
      | none => exact stop _
      | some n =>
        apply rightRows
        intro l c v₁ v₂
        refine chain (single ..) ?_
        intro z r₁ r₂
        cases z with
        | error => exact stop _
        | ok x => exact mapped (ih x _ r₁ r₂)

theorem exactSpan (h : Span t u x y) (e : Same t u) :
    Same x y ∧ ∃ l, x.newest = l ++ t.newest ∧ y.newest = l ++ u.newest := by
  obtain ⟨l,r,a,c,_,g,f,i⟩ := h
  have eq := i (f.mpr (fun k _ => e k))
  exact ⟨fun k => (g k).mpr (.inr (e k)),l,a,by rw [eq]; exact c⟩

theorem committedEq (h : Span t u x y) (e : Same t u) (k : Key) :
    (commit x).get? k = (commit y).get? k := by
  rw [committedScope,committedScope]
  exact (exactSpan h e).1 k

abbrev Pool (s : Session) := Trial (s.plan.scope s.version s.table.grant)

def vary (s : Session) (t : Pool s) : Session :=
  {s with table := {s.table with trial := t}}

variable (s : Session) (l r : Pool s)

theorem rootedEq (k : Session.Ticket) (j : Lean.Json) (root : State) :
    Twin ((vary s l).rooted k j root) ((vary s r).rooted k j root) := by
  obtain ⟨i,src,w⟩ := k
  cases src with
  | hint => exact mapped (promptEq {} w root (s.plan.q.budget 0) ⟨.hint,i,[]⟩ l r)
  | tree fast d =>
    cases fast
    · exact mapped (treesEq false w root d (Page.raw i).root l r)
    · exact mapped (treesEq true w root d (Page.structured i).root l r)

theorem dispatchEq (k : Session.Ticket)
    (a : Except String (Lean.Json × Except String (Option State))) :
    Twin ((vary s l).dispatch k a) ((vary s r).dispatch k a) := by
  unfold Session.dispatch
  split <;> first | exact stop _ | exact rootedEq ..

def WorkEq (a c : s.Work) :=
  a.1 = c.1 ∧ ∃ (es : List (Joint.Init.Entry s.plan.q)) (i : Nat) (x y : Pool s),
    a.2 = {s.table with entries := es, consumed := i, trial := x} ∧
    c.2 = {s.table with entries := es, consumed := i, trial := y} ∧ Span l r x y

theorem visitEq (k : Session.Ticket) :
    WorkEq s l r ((vary s l).visit k) ((vary s r).visit k) := by
  have h := dispatchEq s l r k (Joint.Init.fetch k.w s.table.entries).1.val.result
  exact ⟨h.1,_,_,_,_,rfl,rfl,h.2⟩

theorem workEq :
    WorkEq s l r (vary s l).workItem (vary s r).workItem := by
  have addr (t : Pool s) : (vary s t).address = s.address := rfl
  have layer (t : Pool s) : (vary s t).layer = s.layer := by
    funext c
    rw [Session.layer_eq,Session.layer_eq]
    rfl
  have turn (t : Pool s) : (vary s t).turn = s.turn := rfl
  have prior (t : Pool s) : (vary s t).prior = s.prior := rfl
  have initial (t : Pool s) : (vary s t).initial = s.initial := rfl
  simp only [Session.workItem,addr,layer,turn,prior,initial]
  split
  · rename_i x _ _
    have h := treesEq true x.writing x.state (s.plan.q.budget 0)
      (Page.prior s.table.consumed).root l r
    exact ⟨congrArg (checked x.writing x.candidate) h.1,_,_,_,_,rfl,rfl,h.2⟩
  · (repeat' split) <;> first
      | apply visitEq s l r
      | exact ⟨rfl,_,_,l,r,rfl,rfl,idle ..⟩

-- 只记录一次 advance 可能改变的非试算字段。
structure Cut (s : Session) where
  turn : Nat
  saved : List Hit
  prior : List Hit
  entries : List (Joint.Init.Entry s.plan.q)
  consumed : Nat

def atCut (c : Cut s) (t : Pool s) : Session :=
  {s with turn := c.turn, saved := c.saved, prior := c.prior,
          table := {s.table with entries := c.entries, consumed := c.consumed, trial := t}}

def Together (a b : Except String Session) :=
  (∃ e, a = .error e ∧ b = .error e) ∨
  ∃ (c : Cut s) (x y : Pool s), a = .ok (atCut s c x) ∧ b = .ok (atCut s c y) ∧ Span l r x y

theorem oneEq : Together s l r (vary s l).one (vary s r).one := by
  obtain ⟨ans,es,i,x,y,hx,hy,h⟩ := workEq s l r
  unfold Together Session.one
  simp only [ans,hx,hy]
  cases (vary s r).workItem.1 with
  | error e => exact .inl ⟨e,rfl,rfl⟩
  | ok xs =>
    let a := s.accept xs
    exact .inr ⟨⟨a.turn,a.saved,a.prior,es,i⟩,x,y,rfl,rfl,h⟩

theorem advanceEq (n : Nat) :
    Together s l r ((vary s l).advance n) ((vary s r).advance n) := by
  induction n generalizing s with
  | zero =>
    exact .inr ⟨⟨s.turn,s.saved,s.prior,s.table.entries,s.table.consumed⟩,l,r,rfl,rfl,idle ..⟩
  | succ n ih =>
    rw [Session.advance,Session.advance]
    rcases oneEq s l r with ⟨e,a,b⟩ | ⟨c,x,y,a,b,h⟩
    · rw [a,b]; exact .inl ⟨e,rfl,rfl⟩
    rw [a,b]
    rcases ih (atCut s c x) x y with ⟨e,d,f⟩ | ⟨k,v,z,d,f,g⟩
    · exact .inl ⟨e,d,f⟩
    exact .inr ⟨⟨k.turn,k.saved,k.prior,k.entries,k.consumed⟩,v,z,d,f,glue h g⟩

theorem runEq (n : Nat) :
    (∃ e, (vary s l).run n = .error e ∧ (vary s r).run n = .error e) ∨
    ∃ (j : Lean.Json) (c : Cut s) (x y : Pool s),
      (vary s l).run n = .ok (atCut s c x,j) ∧
      (vary s r).run n = .ok (atCut s c y,j) ∧ Span l r x y := by
  have reason (t : Pool s) : (vary s t).reason = s.reason := rfl
  simp only [Session.run,reason]
  cases s.reason with
  | some msg =>
    exact .inr ⟨_,⟨s.turn,s.saved,s.prior,s.table.entries,s.table.consumed⟩,l,r,rfl,rfl,idle ..⟩
  | none =>
    rcases advanceEq s l r n with ⟨e,a,b⟩ | ⟨c,x,y,a,b,h⟩
    · rw [a,b]; exact .inl ⟨e,rfl,rfl⟩
    rw [a,b]
    exact .inr ⟨_,c,x,y,rfl,rfl,h⟩

-- 与已有地址证书用同一个 fresh 对接。
def Exact {a : α} (i : Run t a) (j : Run u a) (root : Address) :=
  i.val.value = j.val.value ∧ Same i.val.trial j.val.trial ∧
  Audit.Unique t i.val.trial root ∧ Audit.Unique u j.val.trial root ∧
  Audit.fresh t i.val.trial = Audit.fresh u j.val.trial

theorem combine {a : α} {i : Run t a} {j : Run u a} {root : Address}
    (h : Twin i j) (e : Same t u) (hi : Audit.Good i (Audit.Under root))
    (hj : Audit.Good j (Audit.Under root)) : Exact i j root := by
  obtain ⟨eq,m,hm,hn⟩ := exactSpan h.2 e
  exact ⟨h.1,eq,Audit.extract i hi,Audit.extract j hj,by simp [Audit.fresh,hm,hn]⟩

theorem promptTickets (opts : Switches) (w : String) (s : State) (d : Nat)
    (a : Address) (t u : Trial p) (e : Same t u) :
    Exact (prompt opts w s d a t) (prompt opts w s d a u) a :=
  combine (promptEq ..) e (Audit.promptGood ..) (Audit.promptGood ..)

theorem treesTickets (fast : Bool) (w : String) (s : State) (d : Nat)
    (a : Address) (t u : Trial p) (e : Same t u) :
    Exact (trees fast w s d a t) (trees fast w s d a u) a :=
  combine (treesEq ..) e (Audit.treesGood ..) (Audit.treesGood ..)

theorem coldWarm (p : Scope o b) (a : Address) (k : Key) :
    let t : Trial p := {base := {}}
    let u := (request t a k).2
    (request t a k).1.miss = true ∧ (request u a k).1.miss = false := by
  let t : Trial p := {base := {}}
  have cold : lookup t k = none := by simp [lookup,t]
  have warm := afterScope t a k k
  rw [dif_pos rfl] at warm
  change (request t a k).1.miss = true ∧ (request (request t a k).2 a k).1.miss = false
  constructor
  · simp [request,cold]
  · unfold request at warm ⊢
    rw [warm]

#check idle
#print axioms idle
#check glue
#print axioms glue
#check stop
#print axioms stop
#check single
#print axioms single
#check chain
#print axioms chain
#check mapped
#print axioms mapped
#check castBoth
#print axioms castBoth
#check leftRows
#print axioms leftRows
#check rightRows
#print axioms rightRows
#check branch
#print axioms branch
#check promptEq
#print axioms promptEq
#check treesEq
#print axioms treesEq
#check exactSpan
#print axioms exactSpan
#check committedEq
#print axioms committedEq
#check rootedEq
#print axioms rootedEq
#check dispatchEq
#print axioms dispatchEq
#check visitEq
#print axioms visitEq
#check workEq
#print axioms workEq
#check oneEq
#print axioms oneEq
#check advanceEq
#print axioms advanceEq
#check runEq
#print axioms runEq
#check combine
#print axioms combine
#check promptTickets
#print axioms promptTickets
#check treesTickets
#print axioms treesTickets
#check coldWarm
#print axioms coldWarm
end Joint.StepReuse.Traversal.Compare
