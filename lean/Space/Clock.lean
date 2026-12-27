import Std

namespace Rule.Space

/-- 可执行载荷只携带地址与冻结环境。 -/
structure Addr (α : Type) where
  pc : Nat
  env : α
  deriving Repr, DecidableEq

structure Ticket (α : Type) where
  source : Nat
  due : Nat
  job : Addr α
  deriving Repr, DecidableEq

inductive Close where
  | complete | interrupted
  deriving Repr, DecidableEq

structure Registry (κ α : Type) where
  now : Nat := 0
  next : Nat := 0
  agenda : List (Ticket α) := []
  marked : List (Nat × κ) := []
  closed : List (Nat × Close) := []
  deriving Repr, DecidableEq

namespace Registry
variable {κ α : Type}

/-- 来源号连续分配。标记有二元键，声明完成与中断共用同一封口键。 -/
structure Good (b : Registry κ α) : Prop where
  agenda : ∀ t ∈ b.agenda, t.source < b.next ∧ b.now ≤ t.due
  marked : ∀ p ∈ b.marked, p.1 < b.next
  unique : b.marked.Nodup
  closed : ∀ p ∈ b.closed, p.1 < b.next
  once : (b.closed.map Prod.fst).Nodup

theorem initial : Good ({} : Registry κ α) := by constructor <;> simp

def issue (b : Registry κ α) : Nat × Registry κ α := (b.next,{b with next := b.next+1})

theorem issue_good (b : Registry κ α) (h : b.Good) : b.issue.2.Good := by
  exact ⟨fun t ht => ⟨Nat.lt_succ_of_lt (h.agenda t ht).1,(h.agenda t ht).2⟩,
    fun p hp => Nat.lt_succ_of_lt (h.marked p hp),h.unique,
    fun p hp => Nat.lt_succ_of_lt (h.closed p hp),h.once⟩

theorem issue_fresh (b : Registry κ α) (h : b.Good) :
    b.issue.1 ∉ b.closed.map Prod.fst ∧ b.issue.1 ∉ b.marked.map Prod.fst ∧
    b.issue.1 ∉ b.agenda.map Ticket.source := by
  simp only [issue,List.mem_map]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨p,hp,e⟩; exact Nat.ne_of_lt (h.closed p hp) e
  · rintro ⟨p,hp,e⟩; exact Nat.ne_of_lt (h.marked p hp) e
  · rintro ⟨p,hp,e⟩; exact Nat.ne_of_lt (h.agenda p hp).1 e

def delay (b : Registry κ α) (t : Ticket α) : Option (Registry κ α) :=
  if t.source < b.next ∧ b.now < t.due then some {b with agenda := b.agenda ++ [t]} else none

theorem delay_iff (b q : Registry κ α) (t : Ticket α) :
    b.delay t = some q ↔ t.source < b.next ∧ b.now < t.due ∧
      q = {b with agenda := b.agenda ++ [t]} := by
  unfold delay
  split
  · rename_i h
    simp [h.1,h.2,eq_comm (a := q)]
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    exact fun c => h ⟨c.1,c.2.1⟩

theorem delay_good (b q : Registry κ α) (t : Ticket α) (h : b.Good)
    (e : b.delay t = some q) : q.Good := by
  obtain ⟨fresh,future,rfl⟩ := (delay_iff b q t).mp e
  refine ⟨?_,h.marked,h.unique,h.closed,h.once⟩
  intro j hj
  simp only [List.mem_append,List.mem_singleton] at hj
  rcases hj with old|rfl
  · exact h.agenda _ old
  · exact ⟨fresh,Nat.le_of_lt future⟩

theorem no_self_delay (b : Registry κ α) (t : Ticket α) (h : t.due ≤ b.now) :
    b.delay t = none := by simp [delay,Nat.not_lt.mpr h]

/-- 不得越过未取出的到期任务。 -/
def advance (b : Registry κ α) (time : Nat) : Option (Registry κ α) :=
  if b.now ≤ time ∧ b.agenda.all (fun t => time ≤ t.due)
  then some {b with now := time} else none

theorem advance_good (b q : Registry κ α) (time : Nat) (h : b.Good)
    (e : b.advance time = some q) : q.Good ∧ b.now ≤ q.now := by
  unfold advance at e
  split at e
  · rename_i ok
    cases e
    simp only [List.all_eq_true,decide_eq_true_eq] at ok
    exact ⟨⟨fun t ht => ⟨(h.agenda t ht).1,ok.2 t ht⟩,h.marked,h.unique,h.closed,h.once⟩,ok.1⟩
  · contradiction

def takeDue (b : Registry κ α) : List (Ticket α) × Registry κ α :=
  (b.agenda.filter (·.due == b.now),{b with agenda := b.agenda.filter (·.due != b.now)})

theorem due_iff (b : Registry κ α) (t : Ticket α) :
    t ∈ b.takeDue.1 ↔ t ∈ b.agenda ∧ t.due = b.now := by simp [takeDue]

theorem due_exhausted (b : Registry κ α) : b.takeDue.2.takeDue.1 = [] := by
  simp [takeDue,List.eq_nil_iff_forall_not_mem]

theorem due_good (b : Registry κ α) (h : b.Good) : b.takeDue.2.Good ∧
    ∀ t ∈ b.takeDue.2.agenda, b.now < t.due := by
  refine ⟨⟨fun t ht => h.agenda _ (List.mem_filter.mp ht).1,h.marked,h.unique,h.closed,h.once⟩,?_⟩
  intro t ht
  simp [takeDue] at ht
  have lo := (h.agenda t ht.1).2
  omega

theorem due_conservation (b : Registry κ α) :
    (b.takeDue.1 ++ b.takeDue.2.agenda).Perm b.agenda := by
  unfold takeDue
  exact List.filter_append_perm _ _

end Registry
end Rule.Space
