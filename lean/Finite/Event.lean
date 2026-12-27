import Rules.Event

/-! 由实际 G8 段表与其子调用边界求得地址数，证明教主两遍、普通与调用一遍、
    黑猫空段以及多当事人并行情况下，余轨不可能到第六次推进后仍有活动项。 -/
namespace Rule.Event

set_option maxRecDepth 8192

abbrev Stage := String × Nat
abbrev Schedule := List Stage

def credit (s : Stage) : Nat :=
  if callSources.contains s.1 then 1 + calleeMax else 1

def cost (plan : Schedule) := (plan.map credit).sum

def scheduled (k : String) (n : Nat) : Schedule := (List.range n).map fun i => (k,i)

def schedule (r : String × String × Nat) := scheduled r.1 r.2.2
def capacity := max directMax (1 + calleeMax)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem catalogue_checked :
    catalogue.length = 93 ∧ recipes.length = 48 ∧
    directMax = 3 ∧ calleeMax = 2 ∧ stageCount = 6 ∧
    catalogue.all (fun r => 0 < r.2.2 && decide (cost (schedule r) ≤ capacity) &&
      (!callTargets.contains r.1 || decide (cost (schedule r) ≤ calleeMax))) = true ∧
    calls.all (fun e => catalogue.any (fun r => r.1 == e.2) &&
      catalogue.any (fun r => r.1 == e.1 && r.2.2 == 1)) = true := by
  decide

theorem budget_of_mem {r : String × String × Nat} (hr : r ∈ catalogue) :
    cost (schedule r) ≤ capacity ∧
    (r.1 ∈ callTargets → cost (schedule r) ≤ calleeMax) := by
  have chk := List.all_eq_true.mp catalogue_checked.2.2.2.2.2.1 r hr
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at chk
  refine ⟨chk.1.2,fun ht => ?_⟩
  have ht' : callTargets.contains r.1 := List.contains_iff_mem.mpr ht
  exact chk.2.resolve_left (by rw [ht']; decide)

inductive Begin : Schedule → Prop where
  | once {r} : r ∈ catalogue → Begin (schedule r)
  | twice {r} : r ∈ catalogue → Begin (schedule r ++ schedule r)
  | emptyEffect : Begin [("",0)]

theorem cost_cat (p q : Schedule) : cost (p ++ q) = cost p + cost q := by
  induction p with
  | nil => simp [cost]
  | cons x xs ih =>
    simp only [cost,List.cons_append,List.map_cons,List.sum_cons] at *
    rw [ih,Nat.add_assoc]

theorem stage_cap : stageCount = 2 * capacity := rfl
theorem begins {xs : Schedule} (h : Begin xs) : cost xs ≤ stageCount := by
  rw [stage_cap]
  cases h with
  | once h =>
    have := (budget_of_mem h).1
    omega
  | twice h =>
    have := (budget_of_mem h).1
    rw [cost_cat]
    omega
  | emptyEffect => decide

/-- 零长度轨保留槽位。有头轨每次恰好去头，至多插入一个数据表允许的子列。 -/
inductive Advance : Schedule → Schedule → Prop where
  | idle : Advance [] []
  | next (k : Stage) (tail : Schedule) : Advance (k::tail) tail
  | delegated {k : Stage} {r} (tail : Schedule) :
      (k.1,r.1) ∈ calls → r ∈ catalogue → Advance (k::tail) (schedule r ++ tail)

theorem decreases {xs ys : Schedule} (h : Advance xs ys) :
    cost ys ≤ cost xs - 1 := by
  cases h with
  | idle => exact Nat.zero_le _
  | next k tail =>
    have hk : 1 ≤ credit k := by unfold credit; split <;> omega
    simp only [cost,List.map_cons,List.sum_cons]
    omega
  | @delegated k r tail called valid =>
    have src : k.1 ∈ callSources := List.mem_map.mpr ⟨_,called,rfl⟩
    have dst : r.1 ∈ callTargets := List.mem_map.mpr ⟨_,called,rfl⟩
    have hk : credit k = 1 + calleeMax := if_pos (List.contains_iff_mem.mpr src)
    have hb := (budget_of_mem valid).2 dst
    rw [cost_cat]
    simp only [cost,List.map_cons,List.sum_cons,hk] at *
    omega

inductive Parallel : List Schedule → List Schedule → Prop where
  | empty : Parallel [] []
  | more {x y xs ys} : Advance x y → Parallel xs ys → Parallel (x::xs) (y::ys)

theorem predecessor {xs ys : List Schedule} (h : Parallel xs ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, Advance x y := by
  induction h with
  | empty => simp
  | @more x y xs ys m _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact ⟨x, by simp, m⟩
    · obtain ⟨w,hw,a⟩ := ih z h
      exact ⟨w,List.mem_cons_of_mem x hw,a⟩

inductive Trace : Nat → List Schedule → Prop where
  | initial {xs} : (∀ x ∈ xs, Begin x) → Trace 0 xs
  | step {n xs ys} : Trace n xs → Parallel xs ys → Trace (n+1) ys

theorem remaining {n : Nat} {xs : List Schedule} (h : Trace n xs) :
    ∀ x ∈ xs, cost x ≤ stageCount - n := by
  induction h with
  | initial b => intro x hx; rw [Nat.sub_zero]; exact begins (b _ hx)
  | @step n xs ys old pair ih =>
    intro y hy
    obtain ⟨x,hx,m⟩ := predecessor pair _ hy
    have d := decreases m
    have := ih x hx
    omega

theorem address_valid {n : Nat} {xs : List Schedule} (h : Trace n xs)
    {x : Schedule} (hx : x ∈ xs) (active : x ≠ []) : n < stageCount := by
  have hb := remaining h x hx
  cases x with
  | nil => contradiction
  | cons k tail =>
    have hk : 1 ≤ credit k := by unfold credit; split <;> omega
    simp only [cost,List.map_cons,List.sum_cons] at hb
    omega

end Rule.Event
