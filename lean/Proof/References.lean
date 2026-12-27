import Proof.Transition
namespace Forward

theorem reachable_entry {c : Config} {s : State} (reach : Reach c s)
    (i : Nat) (e : Entry) (atIndex : s.log[i]? = some e) :
    ∃ u, Reach c u ∧ u.now = e.after ∧ u.log = s.log.take (i+1) ∧ u.log.length = i+1 := by
  induction reach with
  | first => simp [initial] at atIndex
  | @next s t l prior edge ih =>
    obtain ⟨d,rfl⟩ := step_shape edge
    simp only [appendEdge] at atIndex
    by_cases early : i < s.log.length
    · rw [List.getElem?_append_left early] at atIndex
      obtain ⟨u,r,h,j,k⟩ := ih atIndex
      exact ⟨u,r,h,by simp [appendEdge,List.take_append_of_le_length (show i+1 ≤ s.log.length by omega),j],k⟩
    · obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp atIndex
      simp only [List.length_append,List.length_singleton] at hi
      have pos : i = s.log.length := by omega
      subst i
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at atIndex
      cases atIndex
      exact ⟨_,Reach.next prior edge,rfl,by symm; apply List.take_of_length_le; simp [appendEdge],by simp [appendEdge]⟩

theorem append_references {s t : State} {l : Label} (edge : step s l = .ok t)
    (prior : ∀ (i : Nat) (e : Entry), s.log[i]? = some e → e.after.references (i+1))
    (now : t.now.references t.log.length) :
    ∀ (i : Nat) (e : Entry), t.log[i]? = some e → e.after.references (i+1) := by
  obtain ⟨d,rfl⟩ := step_shape edge
  simp only [appendEdge,List.length_append,List.length_singleton] at now ⊢
  intro i e pos
  by_cases early : i < s.log.length
  · rw [List.getElem?_append_left early] at pos
    exact prior i e pos
  · obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp pos
    simp only [List.length_append,List.length_singleton] at hi
    have hi : i = s.log.length := by omega
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at pos
    cases pos
    exact now

theorem executed_fresh {c : Config} {p : Core} {f : Frozen} {xs : List Applied}
    (ok : Frame.execute c p.board p.limits p.used (.submit f) = .ok xs)
    (n : Nat) (refs : p.references n) :
    (f.index :: p.used).Nodup ∧ f.before = p.board := by
  simp only [Frame.execute] at ok
  split at ok
  · cases ok
  rename_i h
  simp at h
  exact ⟨List.nodup_cons.mpr ⟨h.1,refs.1⟩,h.2.symm⟩

theorem new_index (p : Core) (n : Nat) (h : p.references n) : n ∉ p.used := by
  intro m
  exact (Nat.lt_irrefl n) (h.2.1 n m)

theorem fresh_batch (p : Core) (n : Nat) (h : p.references n) (src : String)
    (rs : List Request) (ms : List Move) (tail : List Program) (done : List Completion) (msgs : List Message) (writes : List Job)
    (remaining : ∀ j ∈ tail, j.inBounds (n+1)) :
    let q := p.batch n src rs ms tail done msgs writes
    ∃ f, q.stack = .submit f :: p.stack ∧ (Frame.submit f).inBounds q (n+1) := by
  exact ⟨_,rfl,⟨Nat.lt_succ_self n,remaining⟩,new_index p n h,rfl⟩

end Forward
