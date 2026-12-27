import Calculus.Machine
namespace Rule.Machine

theorem accepts_iff (n : Normal) (l : Label) : n.accepts l ↔ l ∈ n.labels := by
  rcases l with ⟨m,xs⟩
  simp [Normal.accepts,Normal.labels,Space.Domain.accepts_iff]
  exact and_comm.trans (and_congr_right fun _ => eq_comm)

theorem page_exact (n : Normal) (off count : Nat) :
    n.page off count = (n.labels.drop off).take count := by
  simp [Normal.page,Normal.labels,Space.Domain.page_eq,List.map_drop,List.map_take]

theorem single_mode (n : Normal) {l : Label} (h : l ∈ n.labels) : l.mode = n.mode :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp ((accepts_iff _ _).mpr h)).1

theorem exclusive {p s ls a b} (h : enabled p s = .ok ls)
    (ha : a ∈ ls) (hb : b ∈ ls) : a.mode = b.mode := by
  unfold enabled at h
  cases hn : normalize p s with
  | error e => rw [hn] at h; contradiction
  | ok n =>
    rw [hn] at h
    cases h
    cases n with
    | none => simp at ha
    | some n =>
      simp at ha hb
      exact (single_mode n ha).trans (single_mode n hb).symm

theorem edge_iff {p s l t} :
    step p s l = .ok t ↔ ∃ n, normalize p s = .ok (some n) ∧
      l ∈ n.labels ∧ execute p s n l = .ok t := by
  cases hn : normalize p s with
  | error e => simp [step,hn,Except.bind]
  | ok n =>
    cases n with
    | none => simp [step,hn,Except.bind,dispatch]
    | some n =>
      by_cases h : n.accepts l <;>
        simp [step,hn,Except.bind,dispatch,h,← accepts_iff]

theorem illegal {p s l} (bad : ¬∃ ls, enabled p s = .ok ls ∧ l ∈ ls) :
    ∀ t, step p s l ≠ .ok t := by
  intro t he
  obtain ⟨n,h,hl,_⟩ := edge_iff.mp he
  exact bad ⟨n.labels,by simp [enabled,h,Except.map],hl⟩

theorem terminal {p s w} (h : outcome s = some w) :
    enabled p s = .ok [] ∧ ∀ l t, step p s l ≠ .ok t := by
  unfold outcome at h
  split at h
  · rename_i _ _ he
    simp [step,enabled,normalize,he,Except.map,Except.bind,dispatch]
  · contradiction

theorem deterministic {p s l x y} (h : step p s l = .ok x) (g : step p s l = .ok y) :
    x = y ∧ x.log.getLast? = y.log.getLast? := by
  rw [h] at g
  cases g
  exact ⟨rfl,rfl⟩

theorem record_project (s : State) (l : Label) (ms : List Message) (r : Row)
    (pc : Control.Cursor) (i : String) :
    let t := record s l ms r pc
    observe t i t.log.length = some (s.log.flatMap (fun v => project i v.messages) ++ project i ms) := by
  simp only [observe,record,Nat.le_refl,if_true,List.take_length,List.flatMap_append,
    List.flatMap_singleton]

theorem record_past (s : State) (l : Label) (ms : List Message) (r : Row)
    (pc : Control.Cursor) (i : String) (n : Nat) (h : n ≤ s.log.length) :
    observe (record s l ms r pc) i n = observe s i n := by
  have hn : n ≤ (record s l ms r pc).log.length := by simp [record]; omega
  simp only [observe,if_pos h,if_pos hn]
  simp only [record,List.take_append_of_le_length h]

theorem replay_add (p : Program) (s : State) (xs ys : List Label) :
    replay p s (xs ++ ys) = (replay p s xs).bind (fun t => replay p t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : step p s x <;> simp [replay,h,Except.bind,ih]

theorem replay_reach {p s t xs} (h : replay p s xs = .ok t) : Reach p s t := by
  suffices ∀ a, Reach p s a → replay p a xs = .ok t → Reach p s t from this _ .initial h
  clear h
  induction xs with
  | nil => intro a ha hr; cases hr; exact ha
  | cons x xs ih =>
    intro a ha hr
    cases h : step p a x with
    | error e => simp [replay,h,Except.bind] at hr
    | ok u => exact ih u (.extend ha h) (by simpa [replay,h,Except.bind] using hr)

theorem reach_replay {p s t} (h : Reach p s t) : ∃ xs, replay p s xs = .ok t := by
  induction h with
  | initial => exact ⟨[],rfl⟩
  | @extend a b x _ stepok ih =>
    obtain ⟨xs,h⟩ := ih
    exact ⟨xs ++ [x],by simp [replay_add,h,Except.bind,replay,stepok]⟩

end Rule.Machine
