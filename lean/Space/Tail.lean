import Space.Trigger
namespace Rule.Space

/-- 返回时先清必须后续，再兑现锁定结果或普通中断。 -/
inductive Exit (β : Type) where
  | locked (x : β)
  | leave
  | continueAt
  deriving DecidableEq, Repr

def exitAt (lock : Option β) (request : Bool) : Exit β :=
  match lock with
  | some x => .locked x
  | none => if request then .leave else .continueAt

def Exit.cut : Exit β → Bool
  | .continueAt => false
  | _ => true

structure Returns (κ α : Type) where
  pending : List (Tail κ α)
  signals : List (Signal κ α)
  book : Registry κ α
  deriving Repr, DecidableEq

namespace Registry
variable {κ α : Type}

def sealSource (b : Registry κ α) (i : Nat) (reason : Close) : Registry κ α :=
  { b with closed := (i,reason)::b.closed }

theorem sealSource_good {b : Registry κ α} {i : Nat} (reason : Close) (h : b.Good)
    (valid : i < b.next) (fresh : i ∉ b.closed.map Prod.fst) : (b.sealSource i reason).Good := by
  refine ⟨h.agenda,h.marked,h.unique,?_,List.nodup_cons.mpr ⟨fresh,h.once⟩⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact valid
  · exact h.closed _ hp

def resume (b : Registry κ α) (cut : Bool) (s : Tail κ α) : Option (Returns κ α) :=
  if s.src ≥ b.next then none
  else if s.src ∈ b.closed.map Prod.fst then some ⟨[],[],b⟩
  else if s.rest.isEmpty then some ⟨[],s.signals,b.sealSource s.src .complete⟩
  else if cut then some ⟨[],[],b.sealSource s.src .interrupted⟩
  else some ⟨[s],[],b⟩

theorem no_second_return (b : Registry κ α) (cut : Bool) (s : Tail κ α) (h : b.Good)
    (old : s.src ∈ b.closed.map Prod.fst) : b.resume cut s = some ⟨[],[],b⟩ := by
  obtain ⟨p,hp,hid⟩ := List.mem_map.mp old
  have lt : s.src < b.next := hid ▸ h.closed _ hp
  simp [resume,old,Nat.not_le_of_gt lt]

theorem last_segment (b : Registry κ α) (cut : Bool) (s : Tail κ α)
    (v : s.src < b.next) (fresh : s.src ∉ b.closed.map Prod.fst) (last : s.rest = []) :
    b.resume cut s = some ⟨[],s.signals,b.sealSource s.src .complete⟩ := by
  simp [resume,last,fresh,Nat.not_le_of_gt v]

theorem interrupted (b : Registry κ α) (s : Tail κ α)
    (v : s.src < b.next) (fresh : s.src ∉ b.closed.map Prod.fst) (more : s.rest ≠ []) :
    b.resume true s = some ⟨[],[],b.sealSource s.src .interrupted⟩ := by
  simp [resume,more,fresh,Nat.not_le_of_gt v]

structure Kept (b : Registry κ α) (r : Returns κ α) : Prop where
  good : r.book.Good
  next : r.book.next = b.next
  now : r.book.now = b.now
  delays : r.book.agenda = b.agenda
  closed : b.closed ⊆ r.book.closed
  pending : ∀ s ∈ r.pending, s.src < b.next
  marked : b.marked ⊆ r.book.marked
  completed : ∀ s ∈ r.signals, (s.src,Close.complete) ∈ r.book.closed

theorem resume_good {b : Registry κ α} (cut : Bool) (s : Tail κ α) (h : b.Good)
    (v : s.src < b.next) : ∃ r, b.resume cut s = some r ∧ b.Kept r := by
  unfold resume
  rw [if_neg (Nat.not_le_of_gt v)]
  split
  · exact ⟨_,rfl,⟨h,rfl,rfl,rfl,by simp,by simp,by simp,by simp⟩⟩
  rename_i fresh
  split
  · refine ⟨_,rfl,⟨sealSource_good _ h v fresh,rfl,rfl,rfl,by simp [sealSource],by simp,by simp [sealSource],?_⟩⟩
    intro e he
    obtain ⟨⟨k,a⟩,_,rfl⟩ := List.mem_map.mp he
    simp [sealSource]
  split
  · exact ⟨_,rfl,⟨sealSource_good _ h v fresh,rfl,rfl,rfl,by simp [sealSource],by simp,by simp [sealSource],by simp⟩⟩
  · exact ⟨_,rfl,⟨h,rfl,rfl,rfl,by simp,by simp [v],by simp,by simp⟩⟩

/-- 收齐所有来源尾，短列先封口。当前批的完成信号尚未触发。 -/
def sweep (b : Registry κ α) (cut : Bool) : List (Tail κ α) → Option (Returns κ α)
  | [] => some ⟨[],[],b⟩
  | s::ss => do
    let a ← b.resume cut s
    let r ← a.book.sweep cut ss
    return ⟨a.pending ++ r.pending,a.signals ++ r.signals,r.book⟩

theorem sweep_good {b : Registry κ α} (cut : Bool) (ss : List (Tail κ α)) (h : b.Good)
    (v : ∀ s ∈ ss, s.src < b.next) : ∃ r, b.sweep cut ss = some r ∧ b.Kept r := by
  induction ss generalizing b with
  | nil => exact ⟨_,rfl,⟨h,rfl,rfl,rfl,by simp,by simp,by simp,by simp⟩⟩
  | cons s ss ih =>
    obtain ⟨a,ha,ka⟩ := resume_good cut s h (v _ (by simp))
    obtain ⟨r,hr,kr⟩ := ih ka.good (by rw [ka.next]; exact fun z hz => v z (by simp [hz]))
    refine ⟨⟨a.pending ++ r.pending,a.signals ++ r.signals,r.book⟩,by simp [sweep,ha,hr],
      ⟨kr.good,kr.next.trans ka.next,kr.now.trans ka.now,kr.delays.trans ka.delays,
       fun _ hx => kr.closed (ka.closed hx),?_,fun _ hx => kr.marked (ka.marked hx),?_⟩⟩
    · intro t ht
      rcases List.mem_append.mp ht with left|right
      · exact ka.pending _ left
      · rw [← ka.next]; exact kr.pending _ right
    · intro t ht
      rcases List.mem_append.mp ht with left|right
      · exact kr.closed (ka.completed _ left)
      · exact kr.completed _ right

end Registry
end Rule.Space
