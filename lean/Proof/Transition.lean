import Proof.State
import Proof.Engine
import Model.Automatic
namespace Forward

inductive Reach (c : Config) : State → Prop where
  | first (valid : c.Valid) : Reach c (initial c)
  | next {s t : State} {l : Label} (prior : Reach c s) (edge : step s l = .ok t) : Reach c t

theorem step_shape {s t : State} {l : Label} (h : step s l = .ok t) :
    ∃ d, t = appendEdge s l d := by
  unfold step at h
  cases e : instruction s with
  | error => simp [e,Bind.bind,Except.bind] at h
  | ok i =>
    cases a : i.apply? l <;> simp [e,a,Bind.bind,Except.bind,Except.pure,Pure.pure] at h
    exact ⟨_,h.symm⟩

theorem reachable_history {c : Config} {s : State} (h : Reach c s) :
    s.config = c ∧ c.Valid ∧ (s.log.getLast?.map Entry.after).getD (initial c).now = s.now := by
  induction h with
  | first v => exact ⟨rfl,v,rfl⟩
  | next _ edge ih =>
    obtain ⟨d,rfl⟩ := step_shape edge
    simp [appendEdge,ih.1,ih.2.1]

theorem allowed_iff (s : State) (l : Label) :
    (∃ ls, enabled s = .ok ls ∧ l ∈ ls) ↔ (∃ t, step s l = .ok t) := by
  unfold enabled step
  cases e : instruction s with
  | error => simp [Except.map,Bind.bind,Except.bind]
  | ok i =>
    cases a : i.apply? l <;>
      simp [member_iff,a,Except.map,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem unique_edge {s u v : State} {l : Label}
    (hu : step s l = .ok u) (hv : step s l = .ok v) :
    u = v ∧ u.log.getLast? = v.log.getLast? := by
  have h := Except.ok.inj (hu.symm.trans hv)
  exact ⟨h,congrArg (fun z : State => z.log.getLast?) h⟩

theorem terminal_no_edge (s : State) (w : Seats) (h : outcome s.now = some w) :
    enabled s = .ok [] ∧ ∀ l t, step s l ≠ .ok t := by
  have e : instruction s = .ok .terminal := by
    unfold outcome at h
    cases k : s.now.pc <;> simp [k] at h
    simp [instruction,k,Except.pure,Pure.pure]
  have empty : enabled s = .ok [] := by simp [enabled,e,Except.map,Instruction.labels]
  refine ⟨empty,?_⟩
  intro l t edge
  have r := (allowed_iff s l).mpr ⟨t,edge⟩
  simp [empty] at r

def Label.mode : Label → Nat × Seats
  | .auto => (0,[])
  | .draw _ => (1,[])
  | .pick g _ => (2,g)

theorem exclusive (s : State) (ls : List Label) (h : enabled s = .ok ls)
    (x y : Label) (hx : x ∈ ls) (hy : y ∈ ls) : x.mode = y.mode := by
  unfold enabled at h
  cases e : instruction s with
  | error => simp [e,Except.map] at h
  | ok i =>
    simp [e,Except.map] at h
    subst ls
    cases i <;> simp [Instruction.labels] at hx hy
    · subst x; subst y; rfl
    · rcases hx with rfl|⟨_,_,rfl⟩ <;> rcases hy with rfl|⟨_,_,rfl⟩ <;> rfl
    · obtain ⟨_,_,_,_,rfl⟩ := hx
      obtain ⟨_,_,_,_,rfl⟩ := hy
      rfl
    · obtain ⟨_,_,rfl⟩ := hx
      obtain ⟨_,_,rfl⟩ := hy
      rfl
    · obtain ⟨_,_,rfl⟩ := hx
      obtain ⟨_,_,rfl⟩ := hy
      rfl

theorem replay_complete {s : State} {ls : List Label} {r : Expansion s ls}
    (_h : expand s ls = .ok r) :
    replay s r.labels = .ok r.state ∧ userLabels r.labels = ls :=
  ⟨r.exactReplay,r.exactInput⟩

theorem no_auto_cycle (s t : State) (h : autoRank t < autoRank s) :
    ¬autoRank s < autoRank t := Nat.not_lt_of_ge (Nat.le_of_lt h)

theorem replay_append {s t : State} {ls : List Label} (h : replay s ls = .ok t)
    (rest : List Label) : replay s (ls ++ rest) = replay t rest := by
  induction ls generalizing s with
  | nil => simp [replay] at h; simp [h]
  | cons l ls ih =>
    cases e : step s l with
    | error => simp [replay,e] at h
    | ok next =>
      simp only [replay,e] at h
      simpa only [List.cons_append,replay,e] using ih h

theorem replay_reach {c : Config} {s t : State} {ls : List Label}
    (v : Reach c s) (h : replay s ls = .ok t) :
    Reach c t ∧ t.log.length = s.log.length + ls.length := by
  induction ls generalizing s with
  | nil => simp [replay] at h; subst t; exact ⟨v,by simp⟩
  | cons l ls ih =>
    cases e : step s l with
    | error => simp [replay,e] at h
    | ok next =>
      simp only [replay,e] at h
      have ⟨r,n⟩ := ih (.next v e) h
      obtain ⟨d,rfl⟩ := step_shape e
      exact ⟨r,by simp [n,appendEdge]; omega⟩

theorem reach_replay_iff (c : Config) (s : State) :
    Reach c s ↔ c.Valid ∧ replay (initial c) (s.log.map Entry.label) = .ok s := by
  constructor
  · intro h
    induction h with
    | first v => exact ⟨v,rfl⟩
    | next prev edge ih =>
      obtain ⟨d,rfl⟩ := step_shape edge
      refine ⟨ih.1,?_⟩
      simp only [appendEdge,List.map_append,List.map_cons,List.map_nil]
      rw [replay_append ih.2]
      simp only [replay,edge]
      rfl
  · rintro ⟨v,r⟩
    exact (replay_reach (.first v) r).1

end Forward
