import Proof.Progress
namespace Forward

theorem loop_end_preserves (c : Config) (p : Core) :
    let q := (loopEnd c p).1
    q.board = p.board ∧ q.loop = p.loop ∧ q.day = p.day ∧ q.letters = p.letters ∧
    q.stack = [job (.ending .reward),job (.ending .snapshot),job (.ending .branch)] := by
  simp only [loopEnd]
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem loop_end_progress (s : State) (h : s.now.pc = .active)
    (stack : s.now.stack = [job (.ending .loopEnd)]) :
    ∃ t, step s .auto = .ok t ∧ t.now.board = s.now.board ∧
      t.now.stack = [job (.ending .reward),job (.ending .snapshot),job (.ending .branch)] := by
  let p := {s.now with pc := .active,stack := []}
  let run := fun _ : Unit => loopEnd s.config p
  have ins : instruction s = .ok (.auto run) := by
    simp only [instruction,h,roundInstruction,stack,job]
    rfl
  have keep := loop_end_preserves s.config p
  simp only [step,ins,Bind.bind,Except.bind,Instruction.apply?,Pure.pure,Except.pure,
    Except.ok.injEq,exists_eq_left']
  exact ⟨keep.1,keep.2.2.2.2⟩

theorem loop_exit_preserves (c : Config) (p : Core) (h : p.loop ≤ c.loops) :
    let q := (branch c p).1
    p.loop ≤ q.loop ∧ q.loop ≤ c.loops ∧ q.board = p.board ∧
      q.prev = p.prev ∧ q.letters = p.letters := by
  simp only [branch,Id.run,finish]
  repeat first | split | exact ⟨Nat.le_refl _,h,rfl,rfl,rfl⟩ | exact ⟨Nat.le_succ _,by simp_all; omega, rfl,rfl,rfl⟩

theorem snapshot_progress (s : State) (h : s.now.pc = .active)
    (stack : s.now.stack = [job (.ending .snapshot),job (.ending .branch)]) :
    ∃ t, step s .auto = .ok t ∧ t.now.prev = some s.now.board ∧ t.now.board = s.now.board := by
  let p := {s.now with pc := .active,stack := [job (.ending .branch)],prev := some s.now.board}
  have ins : instruction s = .ok (.auto fun _ => (p,[])) := by
    simp only [instruction,h,roundInstruction,stack,job]
    rfl
  simp only [step,ins,Bind.bind,Except.bind,Instruction.apply?,Pure.pure,Except.pure,
    Except.ok.injEq,exists_eq_left']
  exact ⟨rfl,rfl⟩

end Forward
