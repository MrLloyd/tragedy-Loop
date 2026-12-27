import Space.Cost
namespace Rule.Space.Cost
open Rule.Control

/-- 证明者对各实际自动边给出结构见证。见证中没有预算或下降假设。 -/
def Spawn (spec : Spec) (f : Frame) (out : List Work) : Prop :=
  ∃ s, (f.address,s) ∈ spec ∧ Produces s out

inductive Group (spec : Spec) : List Frame → List Work → Prop
  | nil : Group spec [] []
  | cons {f fs xs ys} : Spawn spec f xs → Group spec fs ys → Group spec (f::fs) (xs ++ ys)

inductive Local (spec : Spec) : List Work → List Work → Prop
  | run {f out rest} : Spawn spec f out → Local spec (.run f :: rest) (out ++ rest)
  | batch {f fs xs ys rest} : Spawn spec f xs → Group spec fs ys →
      Local spec (.together f fs :: rest) ((xs ++ ys) ++ rest)
  | resume (cut : Bool) (n c : Frame) (rest : List Work) :
      Local spec (.resume n c :: rest) (.run (Control.resume cut n c) :: rest)

theorem frame_decreases {spec : Spec} {t : Table} (valid : compile spec = .ok t)
    {f out} (h : Spawn spec f out) : stackCost t out < frameCost t f := by
  obtain ⟨s,member,produces⟩ := h
  rw [frameCost,(checked valid member).2]
  exact Nat.lt_succ_of_le (produced_bound t produces)

theorem group_bound {spec : Spec} {t : Table} (valid : compile spec = .ok t)
    {fs out} (h : Group spec fs out) : stackCost t out ≤ (fs.map (frameCost t)).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hs _ ih =>
    rw [stack_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.le_of_lt (frame_decreases valid hs)) ih

theorem local_decreases {spec : Spec} {t : Table} (valid : compile spec = .ok t)
    {xs ys : List Work} (h : Local spec xs ys) : stackCost t ys < stackCost t xs := by
  cases h with
  | run hs =>
    rw [stack_append]
    exact Nat.add_lt_add_right (frame_decreases valid hs) _
  | batch hs hg =>
    rw [stack_append,stack_append]
    exact Nat.add_lt_add_right
      (Nat.add_lt_add_of_lt_of_le (frame_decreases valid hs) (group_bound valid hg)) _
  | resume cut n c rest =>
    have upper : frameCost t (Control.resume cut n c) ≤ max (frameCost t n) (frameCost t c) := by
      cases cut
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _
    exact Nat.add_lt_add_right (Nat.lt_of_le_of_lt upper (by simp only [workCost]; omega)) _

theorem leave_decreases (t : Table) (cut : Bool) (xs : List Work) {w : Work} {ws : List Work}
    (run : Control.leave cut xs = .ok (.live w ws)) :
    stackCost t (w::ws) < stackCost t xs := by
  cases xs with
  | nil => contradiction
  | cons head rest =>
    cases head with
    | run | together => contradiction
    | resume n c =>
      rw [Control.returning] at run
      cases run
      have upper : frameCost t (if cut then c else n) ≤ max (frameCost t n) (frameCost t c) := by
        split
        · exact Nat.le_max_right _ _
        · exact Nat.le_max_left _ _
      exact Nat.add_lt_add_right (Nat.lt_of_le_of_lt upper (by simp only [workCost]; omega)) _

def futureCost (t : Table) : List Shape → Nat
  | [] => 0
  | s::ss => 1 + s.cost t + futureCost t ss

def rank (t : Table) (future : List Shape) (xs : List Work) :=
  futureCost t future + stackCost t xs

/-- 转入下一阶段时丢弃跳过的入口及剩余当前工作，保留尚未到达的阶段。
    跳转后的实际工作必须由对应入口展开，不能任意重置。 -/
inductive Auto (spec : Spec) : List Shape → List Work → List Shape → List Work → Prop
  | within {future xs ys} : Local spec xs ys → Auto spec future xs future ys
  | stage (skip : List Shape) (xs : List Work) {s rest ys} : Produces s ys →
      Auto spec (skip ++ s::rest) xs rest ys

theorem skip_bound (t : Table) (skip rest : List Shape) :
    futureCost t rest ≤ futureCost t (skip ++ rest) := by
  induction skip with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    rw [List.cons_append,futureCost]
    exact Nat.le_trans ih (Nat.le_add_left ..)

theorem decreases {spec : Spec} {t : Table} (valid : compile spec = .ok t)
    {before after : List Shape} {xs ys : List Work} (edge : Auto spec before xs after ys) :
    rank t after ys < rank t before xs := by
  cases edge with
  | within h => exact Nat.add_lt_add_left (local_decreases valid h) _
  | stage skip xs p =>
    rename_i s
    have available := skip_bound t skip (s::after)
    rw [futureCost] at available
    have consumed := produced_bound t p
    unfold rank
    omega

theorem no_auto_self_loop {spec : Spec} {t : Table} (valid : compile spec = .ok t)
    (future : List Shape) (xs : List Work) : ¬ Auto spec future xs future xs :=
  fun edge => Nat.lt_irrefl _ (decreases valid edge)

theorem no_auto_cycle {spec : Spec} {t : Table} (valid : compile spec = .ok t)
    {a b : List Shape} {xs ys : List Work} (f : Auto spec a xs b ys) : ¬Auto spec b ys a xs :=
  fun g => Nat.lt_asymm (decreases valid f) (decreases valid g)

theorem no_infinite_auto {spec : Spec} {t : Table} (valid : compile spec = .ok t)
    (future : Nat → List Shape) (jobs : Nat → List Work)
    (edges : ∀ i, Auto spec (future i) (jobs i) (future (i+1)) (jobs (i+1))) : False := by
  let r := fun i => rank t (future i) (jobs i)
  have bound (i : Nat) : r i + i ≤ r 0 := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have drop : r (i+1) < r i := decreases valid (edges i)
      omega
  have absurd := bound (r 0+1)
  omega

end Rule.Space.Cost
