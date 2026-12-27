import Proof
open Forward

/- 仅用于检验归纳策略。手造的前缀不可达，不把它当作实际对局错误。 -/
namespace Audit
def synthetic (c : Config) (op : ActionOp) : State :=
  let p : Core := {board := clearBoard c,day := 1,phase := "2",pc := .active, stack := [.run (.action op)]}
  {config := c,now := p,log := [⟨.auto,[],p⟩]}

theorem synthetic_inv (c : Config) (h : c.Valid) (op : ActionOp) : Inv (synthetic c op) := by
  have hl := h.2.2.2.1.1
  have hd := h.2.2.2.1.2
  simp [Inv,synthetic,h,Board.safe,Core.keys,Board.keys,Core.control,Core.references,
    clearBoard,outcome,hl,hd,Frame.inBounds,Program.inBounds]
  refine ⟨hl,hd,?_,?_⟩
  · split <;> simp_all
  · intro i e hAt
    cases i with
    | zero =>
      simp at hAt
      subst e
      simp
    | succ i => simp at hAt

theorem synthetic_unreachable (c : Config) (op : ActionOp) : ¬Reach c (synthetic c op) := by
  intro h
  have bad := ((reach_replay_iff _ _).mp h).2
  change replay (initial c) [.auto] = _ at bad
  cases bad

theorem inv_not_progress (c : Config) (h : c.Valid) :
    ∃ s, s.config = c ∧ Inv s ∧ ¬Reach c s ∧ outcome s.now = none ∧
      ¬ ∃ l t, step s l = .ok t := by
  refine ⟨synthetic c (.place none),rfl,synthetic_inv _ h _,synthetic_unreachable _ _,rfl,?_⟩
  apply (deadlock_iff_error (synthetic c (.place none)) rfl).mpr
  exact ⟨"放置域为空",rfl⟩

theorem inv_not_inductive (c : Config) (h : c.Valid) :
    ∃ s t, s.config = c ∧ Inv s ∧ ¬Reach c s ∧ step s .auto = .ok t ∧ ¬Inv t := by
  let s := synthetic c .exitStep
  let t := (step s .auto).toOption.getD s
  refine ⟨s,t,rfl,synthetic_inv _ h _,synthetic_unreachable _ _,rfl,?_⟩
  intro inv
  have ctl := inv.2.2.2.2.2.2.2.2.1.1
  change t.now.stack ≠ [] ∧ 1 ≤ t.now.day at ctl
  exact ctl.1 rfl

end Audit
