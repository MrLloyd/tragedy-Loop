import Rules.Fixed

namespace Rule.Invariant
open Machine Round

def accepted (x : Result Unit) := x.toOption.isSome

theorem accepted_iff (x : Result Unit) : accepted x = true ↔ x = .ok () := by
  cases x with
  | ok v => cases v; simp [accepted,Except.toOption]
  | error e => simp [accepted,Except.toOption]

/-- 只核验指定前段。每个引用都使用真实后缀，包括片段之外的根。 -/
def segment (σ : Schema) (pt : Nat) (rest : Library) : Library → Bool
  | [] => true
  | d::ds => accepted (checkOne σ pt (ds ++ rest) d) && segment σ pt rest ds

theorem segment_complete {σ pt rest part} (prefixOk : segment σ pt rest part = true)
    (tailOk : check σ pt rest = .ok ()) : check σ pt (part ++ rest) = .ok () := by
  induction part with
  | nil => exact tailOk
  | cons f fs ih =>
    rw [segment,Bool.and_eq_true,accepted_iff] at prefixOk
    rw [List.cons_append,check,ih prefixOk.2]
    exact prefixOk.1

def slice (p : Program) (pt start len : Nat) :=
  segment p.schema pt (p.library.drop (start+len)) ((p.library.drop start).take len)

theorem slice_ok {p pt start len} (h : slice p pt start len = true)
    (tailOk : check p.schema pt (p.library.drop (start+len)) = .ok ()) :
    check p.schema pt (p.library.drop start) = .ok () := by
  have sum := segment_complete h tailOk
  rw [← List.drop_drop,List.take_append_drop] at sum
  exact sum

end Rule.Invariant

namespace Rule.Invariant
open Machine Round

theorem same_infer {σ a b} (same : grant σ a = grant σ b) (lib env path e) :
    infer σ a lib env path e = infer σ b lib env path e := by
  induction e generalizing env path <;> simp only [infer,same, *]

theorem same_check {σ a b} (same : grant σ a = grant σ b) (lib : Library) :
    check σ a lib = check σ b lib := by
  induction lib with
  | nil => rfl
  | cons x xs ih =>
    simp only [check,ih,checkOne,same_infer same,same]

def readable (p : Program) (pt : Nat) :=
  p.schema.all fun f => [View.now,.frozen,.past].all fun w => f.read.contains (pt,w)

theorem permission_eq {p a b} (ha : readable p a = true) (hb : readable p b = true) :
    grant p.schema a = grant p.schema b := by
  funext w k
  unfold grant
  cases e : p.schema.find? (·.name == k) with
  | none => rfl
  | some f =>
    have atPt : ∀ pt, readable p pt = true → f.read.contains (pt,w) = true :=
      fun _ h => List.all_eq_true.mp (List.all_eq_true.mp h f (List.mem_of_find?_eq_some e)) w
        (by cases w <;> simp)
    simp only [Bind.bind,Option.bind,atPt a ha,atPt b hb]

def nodeSlice (p : Program) (i n : Nat) :=
  ((p.nodes.drop i).take n).all fun node => accepted (verifyNode p node)

def legalNodes (p : Program) (i : Nat) :=
  ∀ n ∈ p.nodes.drop i, verifyNode p n = .ok ()

theorem nodes_ok {p i n} (h : nodeSlice p i n = true) (tailOk : legalNodes p (i+n)) :
    legalNodes p i := by
  intro x hx
  rw [← List.take_append_drop n (p.nodes.drop i)] at hx
  rcases List.mem_append.mp hx with first|last
  · exact (accepted_iff _).mp (List.all_eq_true.mp h _ first)
  · exact tailOk x (by simpa [List.drop_drop] using last)

theorem each_success {α : Type} (f : α → Result Unit) (xs : List α)
    (h : ∀ x ∈ xs, f x = .ok ()) : xs.forM f = .ok () := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forM,h x (by simp)]
    exact ih (fun a mem => h a (by simp [mem]))

def auditPts (p : Program) (pts : List Nat) : Result Unit :=
  forIn pts () fun pt _ => do
    Book.audit ⟨p.schema,pt,p.library⟩
    pure (.yield ())

theorem auditable {p : Program} (pts : List Nat) (base : Book.audit ⟨p.schema,0,p.library⟩ = .ok ())
    (initial : readable p 0 = true) (visible : pts.all (readable p) = true) :
    auditPts p pts = .ok () := by
  induction pts with
  | nil => rfl
  | cons pt more ih =>
    rw [List.all_cons,Bool.and_eq_true] at visible
    have same := same_check (permission_eq visible.1 initial) p.library
    have ok : Book.audit ⟨p.schema,pt,p.library⟩ = .ok () := by
      simpa only [Book.audit,same] using base
    unfold auditPts
    rw [List.forIn_cons]
    simp only [ok,Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact ih visible.2

def points (p : Program) := (p.nodes.map Node.point).eraseDups
theorem verified {p : Program} (lib : check p.schema 0 p.library = .ok ())
    (distinct : (p.schema.map Field.name).Nodup)
    (permissions : (0::points p).all (readable p) = true)
    (nodes : legalNodes p 0) : verify p = .ok () := by
  rw [List.all_cons,Bool.and_eq_true] at permissions
  have base : Book.audit ⟨p.schema,0,p.library⟩ = .ok () := by simp [Book.audit,distinct,lib]
  have checks := auditable (points p) base permissions.1 permissions.2
  change (auditPts p (points p) >>= fun _ => p.nodes.forM (verifyNode p)) = _
  rw [checks]
  exact each_success _ _ nodes

end Rule.Invariant
