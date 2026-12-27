import Proof.Descent
namespace Forward

/-- 不假设可达。终局与空的成功枚举恰好一致，错误不会被冒充为空集合。 -/
theorem terminal_iff (s : State) :
    instruction s = .ok .terminal ↔ ∃ w, outcome s.now = some w := by
  cases pc : s.now.pc with
  | active =>
    simp only [instruction,pc,outcome]
    cases roundInstruction s with
    | error => simp [Except.map]
    | ok i => simp [Except.map,i.openDomain]
  | discuss | answer =>
    simp only [instruction,pc,outcome,Pure.pure,Except.pure,MonadExceptOf.throw]
    split <;> simp [Bind.bind,Except.bind]
  | _ => simp [instruction,pc,outcome,Pure.pure,Except.pure]

theorem empty_iff_terminal (s : State) :
    enabled s = .ok [] ↔ ∃ w, outcome s.now = some w := by
  rw [← terminal_iff]
  unfold enabled
  cases instruction s with
  | error => simp [Except.map]
  | ok i =>
    simp only [Except.map,Except.ok.injEq]
    constructor
    · intro h
      apply Classical.byContradiction
      intro ne
      obtain ⟨x,m⟩ := nonterminal_labels i ne
      simp [h] at m
    · rintro rfl; rfl

theorem deadlock_iff_error (s : State) (h : outcome s.now = none) :
    (¬ ∃ l t, step s l = .ok t) ↔ ∃ e, instruction s = .error e := by
  cases eq : instruction s with
  | ok i =>
    have ne : i ≠ .terminal := by
      rintro rfl
      simpa [h] using (terminal_iff s).mp eq
    simp [generated_progress s i eq ne]
  | error e =>
    refine ⟨fun _ => ⟨e,rfl⟩,?_⟩
    rintro _ ⟨l,t,edge⟩
    obtain ⟨ls,ok,_⟩ := (allowed_iff s l).mpr ⟨t,edge⟩
    simp [enabled,eq,Except.map] at ok

theorem event_lookup (c : Config) (valid : c.Valid) (d : Day) (hd : d ∈ c.calendar) :
    ∃ e, c.events.find? (·.key == d.event) = some e := by
  have cal := valid.2.2.2.2.2.2.1
  simp only [Config.calendarOK,Bool.and_eq_true,List.all_eq_true] at cal
  have day := cal.1.2 d hd
  simp only [Config.correctDay,Bool.and_eq_true] at day
  obtain ⟨e,mem,ok⟩ := List.any_eq_true.mp day.1.2
  cases h : c.events.find? (·.key == d.event) with
  | some x => exact ⟨x,rfl⟩
  | none =>
    have nope := List.find?_eq_none.mp h e mem
    simp [((Bool.and_eq_true _ _).mp ok).1] at nope

theorem choose_nonempty (who : Seats) (args : List Value) (k : Value → Change)
    (hne : args ≠ []) : ∃ i, choose who args k = .ok i := by
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨_,rfl⟩

theorem event_ready (s : State) (p : Core) (valid : s.config.Valid) :
    ∃ i, incidentInstruction s p .event = .ok i := by
  simp only [incidentInstruction,Pure.pure,Except.pure]
  split
  · rename_i d hit
    obtain ⟨e,he⟩ := event_lookup _ valid d (List.mem_of_find?_eq_some hit)
    rw [he]
    simp only
    split
    · apply choose_nonempty
      have ne : abilityOrigins p.board "大人物" ≠ [] := pool_nonempty _ _
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
      exact List.ne_nil_of_mem (List.mem_map_of_mem hx)
    · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

end Forward
