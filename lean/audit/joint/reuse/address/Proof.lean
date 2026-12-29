import audit.joint.reuse.SessionCheck

namespace Joint.StepReuse.Traversal.Audit
open Rule Machine
variable {o : Owner} {b : Bool} {p : Scope o b} {α β : Type}
set_option maxHeartbeats 140000

def logA (t : Trial p) := t.newest.map fun r => r.2.address

def Segment (x y : List Address) (P : Address → Prop) :=
  ∃ z, y = z ++ x ∧ z.Nodup ∧ ∀ a ∈ z, P a

variable {x y z : List Address} {P Q R : Address → Prop}

theorem empty (x : List Address) : Segment x x P := ⟨[],rfl,by simp⟩

theorem Segment.weaken (h : Segment x y P) (le : ∀ a, P a → Q a) : Segment x y Q := by
  obtain ⟨l,e,n,m⟩ := h
  exact ⟨l,e,n,fun a ha => le a (m a ha)⟩

theorem join (h : Segment x y P) (g : Segment y z Q)
    (sep : ∀ a, P a → Q a → False) (l : ∀ a, P a → R a) (r : ∀ a, Q a → R a) :
    Segment x z R := by
  obtain ⟨u,rfl,nu,mu⟩ := h
  obtain ⟨v,rfl,nv,mv⟩ := g
  refine ⟨v ++ u,by simp,?_,?_⟩
  · rw [List.Nodup,List.pairwise_append]
    exact ⟨nv,nu,fun a ha c hc eq => sep a (mu a (eq.symm ▸ hc)) (mv a ha)⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (fun h => r a (mv a h)) (fun h => l a (mu a h))

def Under (a c : Address) :=
  c.source = a.source ∧ c.position = a.position ∧ ∃ tail, c.path = a.path ++ tail

def Rows (a : Address) (s : String) (i : Nat) (c : Address) :=
  ∃ j k, i ≤ j ∧ Under (atSlot a s j k j) c

theorem up {a c : Address} {s i k j} (h : Under (atSlot a s i k j) c) : Under a c := by
  obtain ⟨hs,hp,t,e⟩ := h
  exact ⟨hs,hp,⟨⟨s,i,k,j⟩ :: t,by simpa [atSlot] using e⟩⟩

theorem fork {a c : Address} {s i k j s' i' k' j'}
    (h : Under (atSlot a s i k j) c) (g : Under (atSlot a s' i' k' j') c) :
    s = s' ∧ i = i' ∧ k = k' ∧ j = j' := by
  obtain ⟨_,_,t,e⟩ := h
  obtain ⟨_,_,u,f⟩ := g
  have eq := e.symm.trans f
  simp [atSlot] at eq
  exact eq.1

theorem siblings {a c : Address} {s i k}
    (h : Under (atSlot a s i k i) c) (g : Rows a s (i+1) c) : False := by
  obtain ⟨j,_,le,hj⟩ := g
  have := (fork h hj).2.1
  omega

theorem later {a c : Address} {s i} (h : Rows a s (i+1) c) : Rows a s i c := by
  obtain ⟨j,k,e,m⟩ := h
  exact ⟨j,k,by omega,m⟩

abbrev Good {t : Trial p} {v : α} (r : Run t v) (P : Address → Prop) :=
  Segment (logA t) (logA r.val.trial) P

theorem single (t : Trial p) (a : Address) (k : Key) : Good (ask t a k) (Under a) := by
  refine ⟨[a],?_,by simp,by simp [Under]⟩
  change logA (request t a k).2 = _
  unfold request
  cases lookup t k <;> rfl

theorem chain {t : Trial p} {v : Unit → α} {r : Run t (v ())} {f : α → β}
    {g : ∀ y, (u : Trial p) → Run u (f y)}
    (h : Good r P) (hg : ∀ y u, Good (g y u) Q)
    (sep : ∀ a, P a → Q a → False) (l : ∀ a, P a → R a) (right : ∀ a, Q a → R a) :
    Good (bind v r f g) R :=
  join h (hg _ _) sep l right


theorem castGood {t : Trial p} {v w : α} (e : Run t v = Run t w) (r : Run t w)
    (h : v = w) : Good (e.mpr r) P ↔ Good r P := by
  subst w
  rfl

theorem leftRows (f : Label → Report)
    (visit : ∀ l, Address → (u : Trial p) → Run u (f l))
    (hv : ∀ l a u, Good (visit l a u) (Under a))
    (a : Address) (i : Nat) (t : Trial p) (ls : List Label) :
    Good (first f visit a i t ls) (Rows a "edge" i) := by
  induction ls generalizing i t with
  | nil => rw [first]; exact empty _
  | cons l ls ih =>
    rw [first]
    refine chain (hv _ _ _) (Q := Rows a "edge" (i+1)) ?_ (fun _ => siblings)
      (fun _ h => ⟨i,i,Nat.le_refl _,h⟩) (fun _ => later)
    intro r u
    split
    · next h => rw [castGood _ _ (if_pos h)]; exact empty _
    · next h => rw [castGood _ _ (if_neg h)]; exact ih _ _

theorem rightRows (f : Label → Forest)
    (visit : ∀ l, Address → (u : Trial p) → Run u (f l))
    (hv : ∀ l a u, Good (visit l a u) (Under a))
    (a : Address) (i : Nat) (t : Trial p) (ls : List Label) :
    Good (allRows f visit a i t ls) (Rows a "follow" i) := by
  induction ls generalizing i t with
  | nil => rw [allRows]; exact empty _
  | cons l ls ih =>
    rw [allRows]
    exact chain (ih _ _) (Q := Under (atSlot a "follow" i ls.length i))
      (fun _ u => hv l _ u) (fun _ h g => siblings g h)
      (fun _ => later) (fun _ h => ⟨i,ls.length,Nat.le_refl _,h⟩)

theorem branch {C : Prop} (d : Decidable C) {T : Type} {F : T → Prop}
    {n : ¬ C → T} {y : C → T} (hn : ∀ h, F (n h)) (hy : ∀ h, F (y h)) :
    F (Decidable.casesOn (motive := fun _ => T) d n y) := by
  cases d with
  | isFalse h => exact hn h
  | isTrue h => exact hy h

theorem promptGood (opts : Switches) (w : String) (s : State) (d : Nat)
    (a : Address) (t : Trial p) : Good (prompt opts w s d a t) (Under a) := by
  induction d generalizing s a t <;> rw [prompt.eq_def,castGood _ _ (search.eq_def ..)]
  all_goals
    refine branch (F := fun r => Good r (Under a)) _ ?_ ?_
    case refine_2 => intro h; rw [castGood _ _ (if_pos h)]; exact empty _
    intro h; rw [castGood _ _ (if_neg h)]
    refine branch (F := fun r => Good r (Under a)) _ ?_ ?_
    case refine_2 => intro g; rw [castGood _ _ (if_pos g)]; exact empty _
    intro g; rw [castGood _ _ (if_neg g)]
  · exact empty _
  · rename_i d ih
    refine chain (single ..) (Q := Rows a "edge" 0) ?_ ?_ (fun _ => up) ?_
    · intro z u
      cases z with
      | error => exact empty _
      | ok n =>
        cases n with
        | none => exact empty _
        | some n =>
          apply leftRows
          intro l c v
          refine chain (single ..) (Q := Under (atSlot c "search" 0 0 1)) ?_ ?_
            (fun _ => up) (fun _ => up)
          · intro z r
            cases z with
            | error => exact empty _
            | ok x => exact ih x _ r
          · intro _ h g
            have := (fork h g).2.2.2
            contradiction
    · rintro _ h ⟨_,_,_,g⟩
      exact (by decide : "search.normalize" ≠ "edge") (fork h g).1
    · rintro _ ⟨_,_,_,h⟩
      exact up h

theorem mapped {t : Trial p} {v : Unit → α} {r : Run t (v ())} {f : α → β}
    (h : Good r P) : Good (map v r f) P := h

theorem treesGood (fast : Bool) (w : String) (s : State) (d : Nat)
    (a : Address) (t : Trial p) : Good (trees fast w s d a t) (Under a) := by
  induction d generalizing s a t with
  | zero => rw [trees.eq_def]; exact empty _
  | succ d ih =>
    rw [trees.eq_def]
    dsimp only [Nat.casesAuxOn]
    refine (castGood _ _ ?_).mpr ?_
    · rw [forest]
    refine (castGood _ _ ?_).mpr ?_
    · rw [Forest.inspect]
    refine branch (F := fun r => Good r (Under a)) _ ?_ ?_
    · intro h; rw [castGood _ _ (if_neg h)]; exact empty _
    intro h; rw [castGood _ _ (if_pos h)]
    apply mapped
    refine chain (single ..) (Q := Rows a "follow" 0) ?_ ?_ (fun _ => up) ?_
    · intro z u
      cases z with
      | error => exact empty _
      | ok n =>
        cases n with
        | none => exact empty _
        | some n =>
          apply rightRows
          intro l c v
          refine chain (single ..) (Q := Under (atSlot c "forest" 0 0 1)) ?_ ?_
            (fun _ => up) (fun _ => up)
          · intro z r
            cases z with
            | error => exact empty _
            | ok x => exact ih x _ r
          · intro _ h g
            have := (fork h g).2.2.2
            contradiction
    · rintro _ h ⟨_,_,_,g⟩
      exact (by decide : "children.normalize" ≠ "follow") (fork h g).1
    · rintro _ ⟨_,_,_,h⟩
      exact up h

theorem hintGood (w : String) (s : State) (d : Nat) (t : Trial p) (i : Nat) :
    Good (hint w s d t i) (Under ⟨.hint,i,[]⟩) := promptGood ..

theorem fullGood (w : String) (s : State) (d : Nat) (t : Trial p) (page : Page) :
    Good (full w s d t page) (Under page.root) := treesGood ..

-- 由真实票恢复新增段，旧票即使重复也原样保留。
theorem suffix {t u : Trial p} (h : Calls t u) :
    ∃ added, u.newest = added ++ t.newest := by
  induction h with
  | nil => exact ⟨[],rfl⟩
  | one t a k =>
    refine ⟨[⟨k,(request t a k).1⟩],?_⟩
    unfold request
    split <;> rfl
  | seq _ _ l r =>
    obtain ⟨x,hx⟩ := l
    obtain ⟨y,hy⟩ := r
    exact ⟨y ++ x,by rw [hy,hx,List.append_assoc]⟩

theorem tickets {t : Trial p} {v : α} (r : Run t v) (h : Good r P) :
    ∃ added, r.val.trial.newest = added ++ t.newest ∧
      (added.map fun e => e.2.address).Nodup ∧ ∀ e ∈ added, P e.2.address := by
  obtain ⟨l,hl⟩ := suffix r.property.2
  obtain ⟨z,eq,n,m⟩ := h
  unfold logA at eq
  rw [hl,List.map_append] at eq
  have := List.append_cancel_right eq
  subst z
  exact ⟨l,hl,n,fun e he => m _ (List.mem_map_of_mem he)⟩

def origin (k : Session.Ticket) : Address :=
  ⟨match k.source with
    | .hint => .hint
    | .tree true _ => .structured
    | .tree false _ => .raw, k.turn, []⟩

theorem rootedGood (s : Session) (k : Session.Ticket) (j : Lean.Json) (u : State) :
    Good (s.rooted k j u) (Under (origin k)) := by
  obtain ⟨i,src,w⟩ := k
  cases src with
  | hint => exact hintGood w u _ s.table.trial i
  | tree fast d =>
    cases fast
    · exact fullGood w u d s.table.trial (.raw i)
    · exact fullGood w u d s.table.trial (.structured i)

theorem dispatchGood (s : Session) (k : Session.Ticket)
    (r : Except String (Lean.Json × Except String (Option State))) :
    Good (s.dispatch k r) (Under (origin k)) := by
  unfold Session.dispatch
  split <;> first | exact empty _ | exact rootedGood ..

def clock (s : Session) (src : Source) :=
  if src = .prior then s.table.consumed else s.turn

def Progress (s t : Session) :=
  (∀ src, clock s src ≤ clock t src) ∧
  Segment (logA s.table.trial) (logA t.table.trial)
    (fun a => clock s a.source ≤ a.position ∧ a.position < clock t a.source)

theorem reflP (s : Session) : Progress s s := ⟨fun _ => Nat.le_refl _,empty _⟩

theorem transP {s t u : Session} (h : Progress s t) (g : Progress t u) : Progress s u := by
  refine ⟨fun src => Nat.le_trans (h.1 src) (g.1 src), join h.2 g.2 ?_ ?_ ?_⟩
  · exact fun _ x y => Nat.not_lt_of_ge y.1 x.2
  · exact fun _ x => ⟨x.1,Nat.lt_of_lt_of_le x.2 (g.1 _)⟩
  · exact fun _ y => ⟨Nat.le_trans (h.1 _) y.1,y.2⟩

def output (s : Session) (w : s.Work) := logA w.2.trial

theorem work (s : Session) :
    s.workItem.2.consumed = (if s.prior.isEmpty then s.table.consumed else s.table.consumed+1) ∧
    Segment (logA s.table.trial) (output s s.workItem)
      (fun a => a.position = clock s a.source ∧
        (a.source = .prior ↔ s.prior.isEmpty = false)) := by
  have visit (src : Session.Source) (w : String) :
      Segment (logA s.table.trial) (output s (s.visit ⟨s.turn,src,w⟩))
        (fun a => a.position = clock s a.source ∧ a.source ≠ .prior) := by
    have h := dispatchGood s ⟨s.turn,src,w⟩ (Joint.Init.fetch w s.table.entries).1.val.result
    refine h.weaken ?_
    rintro a ⟨e,i,_⟩
    have ne : a.source ≠ .prior := by
      rw [e]
      cases src with
      | hint => simp [origin]
      | tree f d => cases f <;> simp [origin]
    exact ⟨by simpa [clock,ne] using i,ne⟩
  cases e : s.prior with
  | cons x xs =>
    simp only [Session.workItem,e,List.isEmpty_cons,Bool.false_eq_true,if_false]
    refine ⟨rfl,(fullGood x.writing x.state (s.plan.q.budget 0) s.table.trial
      (.prior s.table.consumed)).weaken ?_⟩
    rintro a ⟨ha,hi,_⟩
    change a.source = .prior at ha
    exact ⟨by simpa [clock,ha] using hi,by simp [ha]⟩
  | nil =>
    simp only [Session.workItem,e,List.isEmpty_nil,if_true,Bool.true_eq_false,iff_false]
    (repeat' split) <;> exact ⟨rfl,by first | with_reducible apply visit | exact empty _⟩

theorem oneGood {s t : Session} (h : s.one = .ok t) : Progress s t := by
  rw [Session.one_eq] at h
  cases e : s.batch with
  | error => simp [e,Except.map] at h
  | ok xs =>
    simp only [e,Except.map,Except.ok.injEq] at h
    subst t
    refine ⟨?_,(work s).2.weaken ?_⟩
    · intro src
      simp only [clock,Session.accept,(work s).1]
      split <;> split <;> omega
    · rintro a ⟨ha,hp⟩
      refine ⟨Nat.le_of_eq ha.symm,?_⟩
      rw [ha]
      simp only [clock,Session.accept,(work s).1,hp]
      cases s.prior.isEmpty <;> simp

theorem advanceGood {s t : Session} {n} (h : s.advance n = .ok t) : Progress s t := by
  induction n generalizing s with
  | zero => cases h; exact reflP _
  | succ n ih =>
    rw [Session.advance] at h
    cases e : s.one with
    | error => simp [e,Except.bind] at h
    | ok u =>
      rw [e] at h
      exact transP (oneGood e) (ih h)

theorem runGood {s t : Session} {n j} (ok : s.run n = .ok (t,j)) : Progress s t := by
  cases e : s.reason with
  | some =>
    simp [Session.run,e,Bind.bind,Except.bind,pure,Except.pure] at ok
    rw [← ok.1]
    exact reflP _
  | none =>
    cases a : s.advance n with
    | error => simp [Session.run,e,a,Bind.bind,Except.bind,pure,Except.pure] at ok
    | ok u =>
      simp [Session.run,e,a,Bind.bind,Except.bind,pure,Except.pure] at ok
      rw [← ok.1]
      exact advanceGood a

open _root_.Audit.SessionCheck

theorem batchesGood {s t : Session} (h : Batches s t) : Progress s t := by
  induction h with
  | nil => exact reflP _
  | step ok _ ih => exact transP (runGood ok) ih

theorem issued {q v xs s t} (start : Session.start q v xs = .ok s)
    (g : s.plan.Grant) (h : Batches {s with table := {grant := some g}} t) :
    (logA t.table.trial).Nodup ∧ t.table.consumed + t.prior.length = xs.length ∧
    ∀ a ∈ logA t.table.trial, a.position < clock t a.source := by
  obtain ⟨l,e,n,m⟩ := (batchesGood h).2
  change logA t.table.trial = l ++ [] at e
  rw [List.append_nil] at e
  rw [e]
  exact ⟨n,absolute start g h,fun a ha => (m a ha).2⟩

def fresh (t u : Trial p) :=
  u.newest.take (u.newest.length - t.newest.length)

def Unique (t u : Trial p) (a : Address) :=
  u.newest = fresh t u ++ t.newest ∧
  ((fresh t u).map fun e => e.2.address).Nodup ∧
  ∀ e ∈ fresh t u, Under a e.2.address

theorem extract {t : Trial p} {v : α} (r : Run t v) {a : Address}
    (h : Good r (Under a)) : Unique t r.val.trial a := by
  obtain ⟨l,e,n,m⟩ := tickets r h
  have eq : fresh t r.val.trial = l := by simp [fresh,e]
  unfold Unique
  rw [eq]
  exact ⟨e,n,m⟩

theorem hintTickets (w : String) (s : State) (d : Nat) (t : Trial p) (i : Nat) :
    Unique t (hint w s d t i).val.trial ⟨.hint,i,[]⟩ :=
  extract _ (hintGood ..)

theorem fullTickets (w : String) (s : State) (d : Nat) (t : Trial p) (page : Page) :
    Unique t (full w s d t page).val.trial page.root :=
  extract _ (fullGood ..)

-- 任意 Calls 不满足上述结论，第一张票的命中位与地址无关。
theorem repeatAddress (t : Trial p) (a : Address) (k : Key) :
    let u := (request t a k).2
    let v := (request u a k).2
    Calls t v ∧ logA v = a :: a :: logA t := by
  have add (u : Trial p) : logA (request u a k).2 = a :: logA u := by
    unfold request
    split <;> rfl
  exact ⟨.seq (.one t a k) (.one _ a k),by simp only [add]⟩

#check empty
#print axioms empty
#check Segment.weaken
#print axioms Segment.weaken
#check join
#print axioms join
#check up
#print axioms up
#check fork
#print axioms fork
#check siblings
#print axioms siblings
#check later
#print axioms later
#check single
#print axioms single
#check chain
#print axioms chain
#check castGood
#print axioms castGood
#check leftRows
#print axioms leftRows
#check rightRows
#print axioms rightRows
#check branch
#print axioms branch
#check promptGood
#print axioms promptGood
#check mapped
#print axioms mapped
#check treesGood
#print axioms treesGood
#check hintGood
#print axioms hintGood
#check fullGood
#print axioms fullGood
#check suffix
#print axioms suffix
#check tickets
#print axioms tickets
#check rootedGood
#print axioms rootedGood
#check dispatchGood
#print axioms dispatchGood
#check reflP
#print axioms reflP
#check transP
#print axioms transP
#check work
#print axioms work
#check oneGood
#print axioms oneGood
#check advanceGood
#print axioms advanceGood
#check runGood
#print axioms runGood
#check batchesGood
#print axioms batchesGood
#check issued
#print axioms issued
#check extract
#print axioms extract
#check hintTickets
#print axioms hintTickets
#check fullTickets
#print axioms fullTickets
#check repeatAddress
#print axioms repeatAddress
end Joint.StepReuse.Traversal.Audit
