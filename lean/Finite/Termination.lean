import Finite.Budget

/-! 整场组合定理。只在证明中使用秩，运行不计步。具体规则包仍须对实际入口、栈、
    未完成键与原始标签逐个给出这里所需的递减和进展证明。 -/
namespace Rule.Lifetime

abbrev Earlier {α : Type} [WellFoundedRelation α] (new old : α) : Prop :=
  WellFoundedRelation.rel new old

theorem no_chain {α : Type} [WellFoundedRelation α] (f : Nat → α)
    (desc : ∀ i, Earlier (f (i+1)) (f i)) : False := by
  suffices ∀ x, ∀ i, f i = x → False from this (f 0) 0 rfl
  intro x
  have wf : WellFounded (Earlier (α := α)) := WellFoundedRelation.wf
  induction x using wf.induction with
  | h x ih =>
    intro i he
    subst x
    exact ih (f (i+1)) (desc i) (i+1) rfl

/-- 区域、剩余轮、剩余日、剩余阶段入口。进入决战后改用剩余题数。
    轮前可用 N+1、日内 N+1-j、轮末 0，轮内日期只能在轮数减少时重置。 -/
abbrev Clock := Nat × Nat × Nat × Nat
def playing (loops days phases : Nat) : Clock := (2, loops, days, phases)
def finale (questions : Nat) : Clock := (1, 0, 0, questions)
def finished : Clock := (0, 0, 0, 0)

theorem new_round (l d p d' p' : Nat) :
    Earlier (playing l d' p') (playing (l+1) d p) :=
  .right _ (.left _ _ (Nat.lt_succ_self _))

theorem new_day (l d p p' : Nat) :
    Earlier (playing l d p') (playing l (d+1) p) :=
  .right _ (.right _ (.left _ _ (Nat.lt_succ_self _)))

theorem new_phase (l d p p' : Nat) (h : p' < p) :
    Earlier (playing l d p') (playing l d p) :=
  .right _ (.right _ (.right _ h))

theorem trial (l d p q : Nat) :
    Earlier (finale q) (playing l d p) :=
  .left _ _ (Nat.lt_succ_self _)

theorem correct (q : Nat) :
    Earlier (finale q) (finale (q+1)) :=
  .right _ (.right _ (.right _ (Nat.lt_succ_self _)))

theorem early (l d p : Nat) : Earlier finished (playing l d p) :=
  .left _ _ (show (0:Nat) < 2 by decide)

theorem settle (q : Nat) : Earlier finished (finale q) :=
  .left _ _ (Nat.lt_succ_self _)

/-- 入口、可返回阶段预算、至下一返回点的剩余工作。
    工作包含输入及自动两者，允许用由栈代价导出的上界。 -/
abbrev Rank := Clock × Retry.Budget × Nat

theorem advance {a b : Clock} (ha : Earlier b a) (x y : Retry.Budget) (m n : Nat) :
    Earlier ((b,y,n) : Rank) (a,x,m) := .left _ _ ha

theorem revisit (a : Clock) {x y : Retry.Budget} (hy : Earlier y x) (m n : Nat) :
    Earlier ((a,y,n) : Rank) (a,x,m) := .right _ (.left _ _ hy)

theorem nested (a : Clock) (x : Retry.Budget) {m n : Nat} (hn : n < m) :
    Earlier ((a,x,n) : Rank) (a,x,m) := .right _ (.right _ hn)

variable {S L W : Type}

/-- 标签类型由调用者提供，整个关系不按自动、抽取或玩家选择分支。 -/
inductive Steps (edge : S → L → S → Prop) : S → S → Prop
  | zero (x : S) : Steps edge x x
  | more {x y z : S} {l : L} : Steps edge x y → edge y l z → Steps edge x z

/-- none 表示无限长路径。只有无边点可作为有限最大路径末点。 -/
inductive Maximal (edge : S → L → S → Prop) (start : S) : Option S → Prop
  | finite {z : S} : Steps edge start z → (∀ l y, ¬edge z l y) → Maximal edge start (some z)
  | infinite (s : Nat → S) (labels : Nat → L) :
      s 0 = start → (∀ n, edge (s n) (labels n) (s (n+1))) → Maximal edge start none

theorem stays {edge : S → L → S → Prop} (reachable : S → Prop)
    (closed : ∀ x l y, reachable x → edge x l y → reachable y)
    {x y : S} (hx : reachable x) (path : Steps edge x y) : reachable y := by
  induction path with
  | zero => exact hx
  | more _ step ih => exact closed _ _ _ ih step

theorem maximal_ends (edge : S → L → S → Prop) (outcome : S → Option W)
    (reachable : S → Prop) (rank : S → Rank)
    (closed : ∀ x l y, reachable x → edge x l y → reachable y)
    (progress : ∀ x, reachable x → outcome x = none → ∃ l y, edge x l y)
    (descent : ∀ x l y, reachable x → edge x l y → Earlier (rank y) (rank x))
    {start : S} (h : reachable start) {last : Option S} (run : Maximal edge start last) :
    ∃ z w, last = some z ∧ outcome z = some w := by
  cases run with
  | @finite z path noEdge =>
    cases ho : outcome z with
    | none =>
      obtain ⟨l,y,hy⟩ := progress z (stays reachable closed h path) ho
      exact False.elim (noEdge l y hy)
    | some w => exact ⟨z, w, rfl, ho⟩
  | infinite s ls he allSteps =>
    have reach : ∀ n, reachable (s n) := by
      intro n
      induction n with
      | zero => rwa [he]
      | succ n ih => exact closed _ _ _ ih (allSteps n)
    exact False.elim (no_chain (fun n => rank (s n)) fun i =>
      descent _ _ _ (reach i) (allSteps i))

end Rule.Lifetime
