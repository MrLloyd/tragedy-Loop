import Rules.Reachability
import Rules.ReachableInvariant
import Rules.DriverReplay

/-! F3–F5。直接取本局日志中的标签和消息，不另外选择一条通向同一末盘的路径。 -/
namespace Rule.History
open Machine Round

theorem replay_log {p a b} (empty : a.log = []) (path : Reach p a b) :
    replay p a (b.log.map Event.label) = .ok b := by
  induction path with
  | initial => rw [empty]; rfl
  | @extend s t l _ e ih =>
    obtain ⟨_,log,_⟩ := Space.Safety.exact_event e
    rw [log,List.map_append,replay_add,ih]
    simp [replay,e,Except.bind]

theorem from_log (c s) : GameReach c s ↔ ∃ first,
    Flow.beginGame program extra c = .ok first ∧
    replay program first (s.log.map Event.label) = .ok s := by
  constructor
  · rintro ⟨a,h,p⟩
    exact ⟨a,h,replay_log (Finale.initial_control h).1 p⟩
  · rintro ⟨a,h,p⟩
    exact ⟨a,h,replay_reach p⟩

theorem cut {p a b} (empty : a.log = []) (path : Reach p a b)
    (i : Nat) (hi : i ≤ b.log.length) :
    ∃ t, replay p a ((b.log.take i).map Event.label) = .ok t ∧
      t.log = b.log.take i ∧ ∀ seat j, j ≤ i → observe t seat j = observe b seat j := by
  induction path with
  | initial =>
    rw [empty]
    simp only [List.take_nil,List.map_nil]
    exact ⟨a,rfl,empty,fun _ _ _ => rfl⟩
  | @extend s t l old e ih =>
    obtain ⟨ms,log,_⟩ := Space.Safety.exact_event e
    by_cases pre : i ≤ s.log.length
    · obtain ⟨u,ok,hist,_⟩ := ih pre
      have eq : t.log.take i = s.log.take i := by rw [log,List.take_append_of_le_length pre]
      refine ⟨u,eq.symm ▸ ok,hist.trans eq.symm,?_⟩
      intro seat j small
      have js := Nat.le_trans small pre
      have jt := Nat.le_trans small hi
      have ju : j ≤ u.log.length := by rw [hist,List.length_take]; omega
      simp only [observe,if_pos ju,if_pos jt]
      simp only [hist,List.take_take,Nat.min_eq_left small,
        log,List.take_append_of_le_length js]
    · have len : t.log.length = s.log.length + 1 := by simp [log]
      have same : i = t.log.length := by omega
      rw [same,List.take_length]
      exact ⟨t,replay_log empty (.extend old e),rfl,fun _ _ _ => rfl⟩

theorem domain (c s) (reach : GameReach c s) :
    (enabled program s = .ok [] ↔ ∃ w, outcome s = some w) ∧
    ∀ l, (∃ ls, enabled program s = .ok ls ∧ l ∈ ls) ↔ ∃ u, step program s l = .ok u := by
  cases h : outcome s with
  | some w =>
    obtain ⟨a,b⟩ := terminal (p := program) h
    simp [a,b]
  | none =>
    obtain ⟨ls,a,b,d⟩ := (reachable_modes c s reach h).1
    simp [a,b,d]

theorem launch {c r} (valid : Casting.parse c = .ok r) :
    ∃ s, Flow.beginGame program extra c = .ok s ∧ Invariant.Inv program s ∧
      ∀ t, Flow.beginGame program extra c = .ok t → t = s := by
  obtain ⟨s,init,_⟩ := legal_prefix valid
  refine ⟨s,init,reachable_inv c s ⟨s,init,.initial⟩,?_⟩
  intro t eq
  rw [init] at eq
  cases eq
  rfl

end Rule.History
