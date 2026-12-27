import Model.Frames
namespace Forward
theorem no_double (c : Config) (b : Board) (l : Limits) (used : List Nat) (f : Frozen)
    (h : f.index ∈ used) :
    Frame.execute c b l used (.submit f) = .error "重复或过期提交" := by
  simp [Frame.execute,h]
  rfl

theorem due_removed (t : Timing) (xs : List Delayed) (d : Delayed)
    (h : d ∈ (takeDue t xs).2) : d.due ≠ t := by
  simp [takeDue] at h
  exact h.2

theorem tail_no_submit (c : Config) (b : Board) (l : Limits) (used : List Nat) (f : Frozen) :
    Frame.execute c b l used (.tail f) = .error "当前位置不能提交" := by rfl

theorem interrupted_skip (f : Frozen) :
    Frame.resume true (.resumeAt f) = ([],[⟨"中断",[f.source]⟩]) := by rfl
end Forward
