import Finite.Termination

/-! 同一阶段的返回点。第一次进入与相邻返回之间的步骤由控制栈另证。 -/
namespace Rule.Retry
open Lifetime

structure Menu where
  slots : List V
  context : Context
  history : List Record
  keys : List V
  deriving Repr

def Menu.rank (a : Menu) := budget a.slots a.context a.history a.keys

def Menu.reject (a : Menu) (k : V) (pre post : List Record) : Menu :=
  { a with context := afterRefusal a.context,
           history := a.history ++ pre ++ [⟨(afterRefusal a.context).now, some k⟩] ++ post }

/-- 调用者给出来源键或原始拒绝。只有完成才消耗 slots。
    此关系是证明用的分段描述，不决定一条原始标签是否合法。 -/
inductive Return : Menu → Menu → Prop
  | complete (a b : Menu) (slot : V) :
      slot ∈ a.slots → b.slots = a.slots.erase slot → Return a b
  | refuse (a : Menu) (k : V) (pre post : List Record) :
      k ∈ a.keys → keep a.context a.history (ask k) →
      Neutral a.context pre → Neutral (afterRefusal a.context) post →
      Return a (a.reject k pre post)

theorem return_decreases {x y : Menu} (h : Return x y) : Earlier y.rank x.rank := by
  cases h with
  | complete b k hk he =>
    unfold Menu.rank
    rw [he]
    exact completion_decreases _ _ hk _ _ _ _ _ _
  | refuse k pre post hk ok hp hq =>
    exact refusal_decreases _ _ _ _ _ _ _ hk ok hp hq

theorem visits_finite (menus : Nat → Menu) (h : ∀ n, Return (menus n) (menus (n+1))) :
    False :=
  no_chain (fun n => (menus n).rank) fun n => return_decreases (h n)

theorem lift_return (time : Clock) {a b : Menu} (h : Return a b) (before after : Nat) :
    Earlier ((time,b.rank,after) : Rank) (time,a.rank,before) :=
  revisit time (return_decreases h) before after

end Rule.Retry

namespace Rule.Lifetime.Counterexample

/-! 一轮一天，步骤分为输入和自动提交。再次声明可增长真实槽，
    同时保留退出操作。该副本专用于否定错误终止判据。 -/
inductive State
  | choose (ex : Nat)
  | submit (ex : Nat)
  | done

inductive Label
  | again | stop | auto

inductive Edge : State → Label → State → Prop
  | declare (n : Nat) : Edge (.choose n) .again (.submit n)
  | refuse (n : Nat) : Edge (.submit n) .auto (.choose (n+1))
  | exit (n : Nat) : Edge (.choose n) .stop .done

def autoRank : State → Nat
  | .submit _ => 1
  | _ => 0

theorem auto_strict (a b : State) (h : Edge a .auto b) : autoRank b < autoRank a := by
  cases h
  exact Nat.lt_succ_self _

def run (n : Nat) : State :=
  if n % 2 = 0 then .choose (n/2) else .submit (n/2)

def label (n : Nat) : Label :=
  if n % 2 = 0 then .again else .auto

theorem real_step (n : Nat) : Edge (run n) (label n) (run (n+1)) := by
  unfold run label
  by_cases h : n % 2 = 0
  · have hp : (n+1)%2 ≠ 0 := by omega
    simp only [if_pos h, if_neg hp, show (n+1)/2 = n/2 by omega]
    exact .declare _
  · have hp : (n+1)%2 = 0 := by omega
    simp only [if_neg h, if_pos hp, show (n+1)/2 = n/2 + 1 by omega]
    exact .refuse _

theorem infinite : Maximal Edge (.choose 0) none :=
  .infinite run label rfl real_step

theorem reject_rank {α : Type} [WellFoundedRelation α] (rank : State → α) :
    ¬(∀ a l b, Edge a l b → Earlier (rank b) (rank a)) :=
  fun desc => no_chain (fun n => rank (run n)) fun n => desc _ _ _ (real_step n)

end Rule.Lifetime.Counterexample
